from common import *
import subprocess,hashlib
def build(b):
    cert=rd(f"global_reweight_{b.numerator}_{b.denominator}_receipt.json")
    cols=list(map(F,cert["columns"]));den=math.lcm(*(x.denominator for x in cols))
    nums=[int(x*den) for x in cols];worst=max(nums);assert worst<0
    code="""import Std
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace GlobalN8
/-- Numerators in the canonical 410-type order, with one common positive denominator. -/
def columns : List Int := ["""+",\n".join(map(str,nums))+"]\n"
    code+="def denominator : Nat := "+str(den)+"\n"
    code+="def worst : Int := "+str(worst)+"\n"
    code+="""theorem number_of_types : columns.length = 410 := by decide
theorem denominator_pos : 0 < denominator := by decide
theorem worst_negative : worst < 0 := by decide
theorem all_le_worst : columns.all (fun z => decide (z ≤ worst)) = true := by decide
theorem strict_on_every_type : ∀ z ∈ columns, z < 0 := by
  intro z hz
  have hh := List.all_eq_true.mp all_le_worst z hz
  have hle : z ≤ worst := of_decide_eq_true hh
  exact Int.lt_of_le_of_lt hle worst_negative
#print axioms GlobalN8.strict_on_every_type
end GlobalN8
"""
    src=D/"GlobalN8.lean";src.write_text(code,encoding="utf-8")
    wd="/mnt/d/Proyectos/Mates/Erdos128/HYBRID_ERIKSSON_GLOBAL/global"
    root="/mnt/d/Proyectos/Mates/Erdos128/nexus_bound/.toolchains/lean-4.21.0-linux"
    c=["wsl","-d","Ubuntu-24.04","--cd",wd,"--exec","/usr/bin/env","OMP_NUM_THREADS=1","OPENBLAS_NUM_THREADS=1","MKL_NUM_THREADS=1","TMPDIR="+wd,"LEAN_SYSROOT="+root,"LD_LIBRARY_PATH="+root+"/lib/lean","/usr/bin/timeout","55",root+"/bin/lean","-j","1"]
    ver=subprocess.run(c+["--version"],capture_output=True,timeout=57,check=True)
    s=time.monotonic();z=subprocess.run(["wsl","-d","Ubuntu-24.04","-u","root","--cd",wd,"--exec","/usr/bin/timeout","55","/usr/bin/unshare","--mount","--propagation","private","/bin/bash",wd+"/lean_audit.sh","GlobalN8"],capture_output=True,timeout=57);msg=(z.stdout+z.stderr).decode("utf8",errors="replace");print(msg)
    assert z.returncode==0
    sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    write("lean_receipt.json",dict(version=ver.stdout.decode().strip(),stdout=msg,seconds=time.monotonic()-s,source_sha256=sha(src),olean_sha256=sha(src.with_suffix(".olean")),certificate_sha256=cert["cert_sha256"],beta=str(b)))
if __name__=="__main__":build(F(sys.argv[1]))

