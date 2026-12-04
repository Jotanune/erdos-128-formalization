"""One fair queue for the suite's compiler and read-only cache probes on Windows."""
from contextlib import contextmanager
import msvcrt
import os
from pathlib import Path
import time
from uuid import uuid4

@contextmanager
def lean_slot(*, dependency=False, numeric=False):
    folder = Path(__file__).resolve().parent / ".tmp"
    worker = "lean-numeric" if numeric else "lean-worker"
    queue = folder / (worker+"-queue")
    queue.mkdir(parents=True, exist_ok=True)
    # A reusable reader unblocks all its numeric batches. Its bounded head start
    # never overtakes a worker that has already waited this interval.
    rank = time.perf_counter_ns() - (240_000_000_000 if dependency else 0)
    name = f"{rank:024d}-{os.getpid()}-{uuid4().hex}.ticket"
    # Windows removes this directory entry when the last handle closes,
    # including on forced termination of the waiting process.
    ticket = os.open(queue/name,os.O_CREAT|os.O_EXCL|os.O_RDWR|os.O_TEMPORARY)
    try:
        path = folder / (worker+".lock")
        with path.open("a+b") as lock:
            if path.stat().st_size == 0:
                lock.write(b"0")
                lock.flush()
            lock.seek(0)
            while True:
                if min(os.listdir(queue),default=name) == name:
                    try:
                        msvcrt.locking(lock.fileno(),msvcrt.LK_NBLCK,1)
                        break
                    except OSError:
                        pass
                time.sleep(.08)
            try:
                yield
            finally:
                lock.seek(0)
                msvcrt.locking(lock.fileno(),msvcrt.LK_UNLCK,1)
    finally:
        os.close(ticket)
