"""Reproduce the native evaluator of the archived pricedTable (one worker).

Only upstream compiler-generated IR/C is used. Numerical proof jobs still elaborate
the ordinary Lean source with its original imports, outside the linker's environment.
"""
from argparse import ArgumentParser
from binascii import crc32
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import zlib
from zipfile import ZipFile

from forest_native_run import BASE, OUT, run

REPO = BASE.parent
UPSTREAM = REPO / "agent_spectral_martingale"
MATHLIB = UPSTREAM / "r3_mathlib"
BAT = MATHLIB / ".lake/packages/batteries"
CACHE = UPSTREAM / "r3_cache"
LEAN = REPO / "nexus_bound/.toolchains/lean-4.21.0-linux"
TARGET = "l_SparseHalfSuite_Cuts_DirectPanels_DegreeTape_pricedTable"
CFLAGS = ["-O2", "-DNDEBUG", "-fPIC", "-shared", "-Iinclude"]
LIBS = ["-L../../../nexus_bound/.toolchains/lean-4.21.0-linux/lib/lean", "-Wl,-z,defs", "-lleanshared"]
NATIVE = ["--load-dynlib=./libArchiveRat.so", "--load-dynlib=./libNativeArchiveIR.so",
          "--plugin=./libNativeArchiveIR.so", "-Dinterpreter.prefer_native=true"]
MODULES = ("Batteries.Data.Nat.Gcd", "Batteries.Data.Rat.Basic")
THREADS = {v: "1" for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS")}


def digest(path):
    with path.open("rb") as stream:
        return sha256(stream.read()).hexdigest()


def wsl(args):
    folder = "/mnt/" + OUT.drive[0].lower() + OUT.as_posix()[2:]
    proc = subprocess.run(["wsl", "-d", "Ubuntu-24.04", "--cd", folder, "--exec",
                           "/usr/bin/env", "TMPDIR="+folder+"/tmp", *[k+"="+v for k,v in THREADS.items()],
                           "/usr/bin/timeout", "55", *args],
                          timeout=59, capture_output=True, check=True, encoding="utf-8")
    return proc.stdout


def unpack_headers():
    # The historic distribution installed only the compiler and libraries. Read
    # the six headers from the saved range of the very same official release.
    segment = (OUT / "headers.zipseg").read_bytes()
    tail = LEAN.parent / "lean-linux-zip.tail"
    release_size = 600043098
    segment_start = 4650742
    expected = {"lean.h", "config.h", "lean_libuv.h", "version.h", "lean_gmp.h", "mimalloc.h"}
    header_hashes = {}
    with ZipFile(tail) as z:
        for i in z.infolist():
            if i.filename.removeprefix("lean-4.21.0-linux/include/lean/") not in expected:
                continue
            offset = i.header_offset + release_size - tail.stat().st_size - segment_start
            sig, _, _, method, _, _, _, _, _, name_len, extra_len = struct.unpack_from("<I5H3I2H",segment,offset)
            assert sig == 0x04034b50
            p = offset + 30
            assert segment[p:p+name_len].decode() == i.filename
            p += name_len + extra_len
            data = segment[p:p+i.compress_size]
            data = zlib.decompress(data,-15) if method == 8 else data
            assert len(data) == i.file_size and crc32(data) == i.CRC
            name = Path(i.filename).name
            f = OUT / "include/lean" / name
            f.parent.mkdir(parents=True, exist_ok=True)
            if not f.exists():
                f.write_bytes(data)
            assert f.read_bytes() == data
            header_hashes[name] = digest(f)
    assert header_hashes.keys() == expected
    return {"distribution":"https://github.com/leanprover/lean4/releases/download/v4.21.0/lean-4.21.0-linux.zip",
            "bytes":"4650742-4679000/600043098","range_sha256":digest(OUT/"headers.zipseg"),
            "index_tail_sha256":digest(tail),"headers_sha256":header_hashes}


def manifest(rebuild):
    os.environ.update(THREADS)
    headers = unpack_headers()
    owner_modules = sorted({line.split(" ",1)[0] for line in (OUT/"NativeArchiveIR.symbols").read_text().splitlines()})
    archived = dict(s.split() for s in (CACHE/"r3_required.txt").read_text().splitlines() if len(s.split()) == 2)
    if rebuild:
        (OUT/"official-cache").mkdir(exist_ok=True)
        wsl(["../../../agent_spectral_martingale/r3_cache/leantar", "--jobs", "1",
             "-C", "official-cache", "-f", "-x", *["../../../agent_spectral_martingale/r3_cache/"+archived[n] for n in MODULES]])
    bymod = {}
    for mod in [*MODULES,*owner_modules]:
        p = Path(*mod.split("."))
        if mod in MODULES:
            src = BAT/p.with_suffix(".lean")
            c = BAT/".lake/build/ir"/p.with_suffix(".c")
            obj = BAT/".lake/build/lib/lean"/p.with_suffix(".olean")
            for f in (c,obj):
                same = OUT/"official-cache"/f.relative_to(MATHLIB)
                assert digest(same) == digest(f), str(f)
        elif mod.startswith("Mathlib."):
            src = MATHLIB/p.with_suffix(".lean")
            obj = MATHLIB/".lake/build/lib/lean"/p.with_suffix(".olean")
        else:
            assert mod.startswith("Main_Forest")
            src = BASE/"lean_suite"/p.with_suffix(".lean")
            obj = src.with_suffix(".olean")
        rec = {"source_sha256":digest(src), "object_sha256":digest(obj)}
        if mod in MODULES:
            rec.update(official_archive=archived[mod], archive_sha256=digest(CACHE/archived[mod]),
                       cached_generated_C_sha256=digest(c))
        bymod[mod] = rec
    cs = ["../../../agent_spectral_martingale/r3_mathlib/.lake/packages/batteries/.lake/build/ir/"
          +n.replace(".","/")+".c" for n in MODULES]
    cmd1 = ["gcc", *CFLAGS, *cs, *LIBS, "-o", "libArchiveRat.so"]
    cmd2 = ["gcc", *CFLAGS, "NativeArchiveIR.c", "-L.", "-lArchiveRat", LIBS[0],
            "-Wl,--version-script=exports.map", *LIBS[1:], "-o", "libNativeArchiveIR.so"]
    if rebuild:
        assert run("recreate-ir", ["--run","NativeExtract.lean"], 53)["returncode"] == 0
        wsl(cmd1)
        wsl(cmd2)
    exported = sorted(s.split()[-1] for s in wsl(["nm","-D","--defined-only","libNativeArchiveIR.so"]).splitlines())
    assert exported == sorted(["initialize_NativeArchiveIR",TARGET,TARGET+"___boxed"])
    packages = json.loads((MATHLIB/"lake-manifest.json").read_bytes())["packages"]
    bat_rev = next(d["rev"] for d in packages if d["name"] == "batteries")
    assert bat_rev == (BAT/".r3_pinned").read_text().strip() == "8d2067bf518731a70a255d4a61b5c103922c772e"
    out = dict(lean="4.21.0", lean_binary_sha256=digest(LEAN/"bin/lean"),
               lean_runtime_sha256=digest(LEAN/"lib/lean/libleanshared.so"), headers=headers,
               mathlib="308445d7985027f538e281e18df29ca16ede2ba3", batteries=bat_rev,
               lake_manifest_sha256=digest(MATHLIB/"lake-manifest.json"), checked_objects=bymod,
               closure_declarations=len((OUT/"NativeArchiveIR.symbols").read_text().splitlines()),
               gcc=wsl(["gcc","--version"]).splitlines()[0], link_commands=[cmd1,cmd2],
               archive_exports=exported, proof_flags=NATIVE, threads=1,
               readme="NativeExtract uses the existing checked IR for code generation only. Each proof imports the original objects as usual.",
               files={f:digest(OUT/f) for f in ["NativeExtract.lean","NativeArchiveIR.symbols","NativeArchiveIR.c",
                                                 "exports.map","libArchiveRat.so","libNativeArchiveIR.so",
                                                 "lean_native.sh"]})
    (OUT/"build-manifest.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print(f"{len(bymod)} source/object pairs; {out['closure_declarations']} native declarations; {len(exported)} exported symbols")

if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--rebuild",action="store_true")
    manifest(parser.parse_args().rebuild)
