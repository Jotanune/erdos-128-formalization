"""Admit one additional low-priority numerical job only while the host has spare capacity."""
import ctypes
import os
import time
from ctypes import wintypes

def host_window():
    if os.name!="nt":
        return False
    api=ctypes.windll.kernel32
    def ticks():
        values=[ctypes.c_ulonglong() for _ in range(3)]
        if not api.GetSystemTimes(*(ctypes.byref(v) for v in values)):raise ctypes.WinError()
        return [v.value for v in values]
    first=ticks()
    time.sleep(.45)
    second=ticks()
    idle,kernel,user=[b-a for a,b in zip(first,second)]
    class Memory(ctypes.Structure):
        _fields_=[("length",wintypes.DWORD),("percent",wintypes.DWORD)]+[
            (field,ctypes.c_ulonglong) for field in ("physical","available","page","free_page","virtual","free_virtual","extended")]
    memory=Memory()
    memory.length=ctypes.sizeof(memory)
    if not api.GlobalMemoryStatusEx(ctypes.byref(memory)):raise ctypes.WinError()
    return kernel+user>0 and idle/(kernel+user) >= .40 and memory.available >= (5<<30)
