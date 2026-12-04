"""One idle-priority Windows worker on a designated efficiency core."""
import ctypes as C
from ctypes import wintypes as W
from contextlib import nullcontext
import struct
import sys
import os

def bind(cpu):
    api=C.windll.kernel32
    api.GetCurrentProcess.restype=W.HANDLE
    api.SetProcessAffinityMask.argtypes=(W.HANDLE,C.c_size_t)
    api.SetPriorityClass.argtypes=(W.HANDLE,W.DWORD)
    n=W.ULONG();api.GetSystemCpuSetInformation(None,0,C.byref(n),None,0)
    buf=C.create_string_buffer(n.value)
    if not api.GetSystemCpuSetInformation(buf,n.value,C.byref(n),None,0):raise C.WinError()
    records=[]
    offset=0
    while offset<n.value:
        size,kind,idx,group=struct.unpack_from("<IIIH",buf.raw,offset)
        logical,core,_,_,eff,flags=struct.unpack_from("<6B",buf.raw,offset+14)
        if kind==0 and group==0:records.append((logical,eff,flags))
        offset+=size
    if len({r[1] for r in records})<2 or not any(c==cpu and e==min(v[1] for v in records) and f & 6 == 0 for c,e,f in records):
        raise RuntimeError("The chosen logical processor is unavailable or is not an efficiency core")
    proc=api.GetCurrentProcess()
    if not api.SetPriorityClass(proc,0x40) or not api.SetProcessAffinityMask(proc,1<<cpu):raise C.WinError()
    for name in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):assert os.environ[name]=="1"

if __name__=="__main__":
    cpu,first,last,budget=map(int,sys.argv[1:])
    bind(cpu)
    import forest_shared_scan as scan
    # This process is isolated on a single efficiency core. The Lean-worker lock
    # remains unchanged for Lean itself and for all unrestricted worker processes.
    scan.lean_slot=nullcontext
    print("efficiency logical processor",cpu,"idle priority; blocks",first,last,flush=True)
    scan.run(first,last,budget)
