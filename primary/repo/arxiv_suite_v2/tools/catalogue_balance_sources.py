"""Verify the primary proof and reception bytes for the local optimality claims."""
from hashlib import sha256
from pathlib import Path
import json
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]
CATALOGUE = ROOT / "Checkpoint1/02_RESULTADOS/catalogo.json"
ARCHIVE = ROOT / "Checkpoint1/01_INVENTARIO/copias/lote-0044.zip"
PROOFS = {
    "K01": ("LB22", "LR08"),
    "K02": ("LB23", "LR08"),
    "K03": ("LB23", "LB24", "LR08"),
    "K04": ("LB24B", "LB24C"),
    "K05": ("LB26", "LR09"),
    "K06": ("LB76",),
}

def pinned_sources():
    entries = json.loads(CATALOGUE.read_bytes())
    proofs = {}
    with ZipFile(ARCHIVE) as archive:
        for record in entries:
            key = record["id"]
            if key not in PROOFS:
                continue
            assert tuple(f["id"] for f in record["fuentes"]) == PROOFS[key]
            files = {}
            for file in record["fuentes"]:
                data = archive.read(file["ruta"])
                digest = sha256(data).hexdigest()
                assert digest == file["sha256"]
                files[file["id"]] = dict(member=file["ruta"], sha256=digest)
            proofs[key] = dict(archive=ARCHIVE.relative_to(ROOT).as_posix(), members=files)
    assert set(proofs) == set(PROOFS)
    return proofs
