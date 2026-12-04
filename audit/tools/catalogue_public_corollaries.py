"""Checked public implications of primary numbered results of the old book."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from census import OUT

def public_corollaries(typeset):
    papers={}
    for lang in ("en","es"):
        p=OUT/"main_paper"/lang/f"main_{lang}.tex"
        lines=p.read_text("utf8").splitlines()
        data={}
        for name,fragment in [("cut",r"\rho\notin(0.2486,0.3197)"),("lottery","(tP_0-t^2 C)/2")]:
            matches=[(i,s) for i,s in enumerate(lines,1) if fragment in s]
            assert len(matches)==1
            i,s=matches[0]
            data[name]=dict(file=p.relative_to(OUT).as_posix(),line=i,
                            text_sha256=sha256(s.encode()).hexdigest())
        papers[lang]=data
    assert (Fraction("0.2486"),Fraction("0.3197"))==(Fraction(1243,5000),Fraction(3197,10000))
    results={}
    for key,marker,reason in [
        ("X38",r"1243/5000<\rho_G<3197/10000",
         "La forma ponderada de BCL incluye ambos extremos. Para un corte mínimo equilibrado las dos orillas físicas tienen coste medio i/2. Si β>1/50 resulta i>1/25."),
        ("X39",r"p^2i+pq\rho_G/2",
         "La identidad de la lotería sólo usa y≥1/2 y C=P₀−i. Con t=p y q=1−p, tP₀−t²C=p²i+pqρ/2. Fuera de la ventana sustituir i≤1/25 da 2β−1/25≤q[pρ/2−(1+p)/25].")
    ]:
        loci=[p for p in typeset[key]["typeset_archive"] if marker in p["statement_tex"]]
        assert loci
        results[key]=dict(disposition="consecuencia explícita de un resultado del artículo",
            article="main",tex_anchor="sec:density-purchases",primary_member=loci[0]["file"],
            primary_sha256=loci[0]["file_sha256"],primary_line=loci[0]["first_line"],
            primary_bilingual_paragraph=papers,location_note=reason,new_proof_validation=False)
    return results
