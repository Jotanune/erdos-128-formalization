from pathlib import Path
import sys
own=Path(__file__).resolve().parent
physical=own.parent.parent/"c2_physical"/"next"
sys.path.insert(0,str(physical))
import library as arms
assert Path(arms.__file__).resolve()==physical/"library.py"

