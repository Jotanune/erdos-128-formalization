"""Extract the pinned archives in a private WSL tree and compare the old objects."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

SUITE = Path.cwd()
WORK = SUITE / "build/measure_env"
SP = SUITE.parent / "agent_spectral_martingale"
OLD = SP / "r3_cache"
HIST = SUITE / "lean_suite/.library"
ROOT = Path("/home/jnune/arxiv_suite_v2_measure_4_21_0")
STAGE = ROOT / "extracted"
OVERLAY = ROOT / "new_objects"

def sha(path):
    with path.open("rb") as f:
        h = hashlib.sha256()
        while data := f.read(1024 * 1024):
            h.update(data)
        return h.hexdigest()

def store(path, value):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")
    tmp.replace(path)

def main():
    source = json.loads((WORK / "sources.json").read_text())
    archives = json.loads((WORK / "archive-receipts.json").read_text())
    for directory in (STAGE, OVERLAY):
        directory.mkdir(parents=True, exist_ok=True)
    records = {}
    modules = list(archives)
    for begin in range(0, len(modules), 80):
        group = modules[begin:begin + 80]
        paths = []
        for name in group:
            data = archives[name]
            folder = OLD if data["source"] == "historical" else WORK / "downloads"
            path = folder / data["archive"]
            if sha(path) != data["sha256"]:
                raise ValueError(f"Archive hash changed: {path}")
            paths.append(str(path))
        subprocess.run([OLD / "leantar", "--jobs", "1", "-x", "-j", "-"], cwd=STAGE,
                       input=json.dumps(paths), text=True, check=True, timeout=60)
        for name in group:
            part = Path(*name.split("."))
            pkg = source["sources"][name]["package"]
            root = STAGE if pkg == "mathlib" else STAGE / ".lake/packages" / pkg
            base = root / ".lake/build/lib/lean"
            obj = base / part.with_suffix(".olean")
            key = sha(obj)
            if name in source["historical"]:
                if key != sha(HIST / part.with_suffix(".olean")):
                    raise ValueError(f"Different historical object: {name}")
            else:
                target = OVERLAY / part
                target.parent.mkdir(parents=True, exist_ok=True)
                for f in obj.parent.glob(obj.stem + ".*"):
                    if f.name[len(obj.stem):] not in {".olean", ".olean.private", ".olean.server", ".ir"}:
                        continue
                    dest = target.parent / f.name
                    if dest.exists() and not dest.samefile(f):
                        raise ValueError(f"Existing shadow object: {dest}")
                    if not dest.exists():
                        os.link(f, dest)
            records[name] = {"olean_sha256": key, "archive": archives[name]["archive"],
                             "historical_binary_identical": name in source["historical"]}
        print(f"Verified objects: {len(records)}/{len(modules)}", flush=True)
    expected_overlay = {Path(*name.split(".")).with_suffix(".olean")
                        for name in records if name not in source["historical"]}
    if expected_overlay != {f.relative_to(OVERLAY) for f in OVERLAY.rglob("*.olean")}:
        raise ValueError("Overlay has unexpected objects")
    image = WORK / "measure_library.sqfs"
    draft = WORK / "measure_library.pending.sqfs"
    subprocess.run(["mksquashfs", OVERLAY, draft, "-noappend", "-processors", "1",
                    "-comp", "lz4", "-no-progress", "-all-root", "-all-time", "0", "-mkfs-time", "0"],
                   check=True)
    draft.replace(image)
    store(WORK / "object-receipts.json", records)
    store(WORK / "overlay.json", {"commit": source["mathlib_commit"], "pins": source["pins"],
          "lake_manifest_sha256": source["lake_manifest_sha256"], "roots": source["roots"],
          "modules": len(records), "identical_historical_objects": len(source["historical"]),
          "new_objects": len(expected_overlay), "image_sha256": sha(image),
          "historical_image_sha256": sha(OLD / "r3_library.sqfs"),
          "source_manifest_sha256": sha(WORK / "sources.json"),
          "closure_sha256": sha(WORK / "closure.json"),
          "archive_receipts_sha256": sha(WORK / "archive-receipts.json"),
          "object_receipts_sha256": sha(WORK / "object-receipts.json")})

if __name__ == "__main__":
    main()

