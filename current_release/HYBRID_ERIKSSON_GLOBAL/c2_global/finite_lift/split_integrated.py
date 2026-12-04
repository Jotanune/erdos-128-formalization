"""List the four hand-checked integration modules in dependency order."""
from pathlib import Path
import json
import os

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

HERE = Path(__file__).resolve().parent
MODULES = ["GramLedgerBasic", "GramLedgerSymmetry", "GramLedgerNegative", "Integrated243"]

if __name__ == "__main__":
    for module in MODULES:
        assert (HERE / f"{module}.lean").is_file(), module
    (HERE / "integration_modules.json").write_text(json.dumps(MODULES, indent=1), encoding="utf-8")

