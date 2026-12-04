"""Identify the different quantified claims about the fixed seven-coordinate fibre."""
import json
from fractions import Fraction
from catalogue_selected_support import archived
from census import OUT

def profile_records():
    d=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    out={}
    def read(key,evidence):
        c=d["checkpoint/"+key]
        r=next(r for r in c["listed_sources"] if r["id"]==evidence)
        a=json.loads("\n".join(l for _,l in archived(r['lote'],r['ruta'],r['sha256'],r['bytes'])))
        return r,a
    def add(key,refs,note,values,kind="verificación racional con guardas de la fibra formal fijada"):
        fields=d["checkpoint/"+key]["statement_fields"]; r=refs[0]
        out[key]=dict(disposition=kind, primary_member=r["ruta"],primary_archive=r["lote"],primary_sha256=r["sha256"],
            receipt_sources=[dict(member=x["ruta"],archive=x["lote"],sha256=x["sha256"]) for x in refs],
            historical_conclusion=fields["consecuencia"],historical_hypotheses=fields["hipotesis"],
            historical_limitations=fields["limitaciones"],historical_universe=fields["universo"],
            verified_receipt_values=values,public_theorem_mapping=False,location_note=note)
    r,a=read("IP01","P6QR")
    supports=a["two_new_existing_PSD_supports"]
    assert [s["constant_direction_exact"] for s in supports]==[["1/25","-1","3/10"],["-3/25","8/25","1"]]
    assert all(Fraction(s["negative_value_at_old_vertex_exact"])<0 and Fraction(s["positive_scale_exact"])>0 for s in supports)
    add("IP01",[r],"Las dos direcciones constantes de matrices ya disponibles reducen el politopo de la fibra. Se comprueba la separación de los vértices ensayados sin afirmar la enumeración completa de los 20 vértices del politopo.",supports)
    r,a=read("IP02","P6QR")
    assert a["all38_linear_slacks_strict"] and a["all110_Q_nonnegative"] and len(a["ten_Gram_results"])==10
    assert all(u["all_nonnegative"] for u in a["ten_Gram_results"])
    assert Fraction(a["verified_positive_interior_linf_radius_exact"])>0
    add("IP02",[r],"En ese perfil racional pasan las 38 guardas y las diez matrices; el cálculo no hace realizable el perfil como grafo.",dict(q=a["q_exact"],gram=a["ten_Gram_results"],radius=a["verified_positive_interior_linf_radius_exact"]))
    r,a=read("IP03","P6AR");s,b=read("IP03","P6AD")
    assert a["all30936_planes"]==a["unique_slopes"]==b["authentic_lines_checked_at_astar"]==30936
    assert (a["real_lower_hull_lines"],a["segments_in_closed_0_1"])==(11,3)
    assert Fraction(a["max_score_exact"])==Fraction(b["negative_maximum_exact"])<0
    assert Fraction(a["optimal_alpha_exact"])==Fraction(b["maximizer_alpha_exact"])
    add("IP03",[r,s],"Máximo de la envolvente de 30.936 rectas para dos adjuntos del modelo fijado; los once tramos reales dejan tres en la mezcla convexa.",dict(maximum=a["max_score_exact"],parameter=a["optimal_alpha_exact"]))
    r,a=read("IP04","P6SR")
    assert a["all2890_family_CE_vectors_equal_actual_accepted_vectors"] and a["signed_A_NOT_assumed_nonnegative"]
    assert Fraction(a["negative_maximum_M_exact"])<0 and Fraction(a["zero_canonical_combination_score_exact"])==0
    add("IP04",[r],"La normalización por A+B se aplica al cono canónico de los dos adjuntos concretos. Los dos test de anclaje son necesarios para positividad del factor; no caracterizan por sí solos la legalidad de las 2.890 componentes.",dict(det=a["two_coordinate_determinant_exact"],maximum=a["negative_maximum_M_exact"]))
    r,a=read("IP06","P6TIME")
    assert a["model_status"].endswith("kTimeLimit") and a["info"]["ipm_iteration_count"]==61
    assert a["diagnostic"]["numeric_only_NOT_a_certificate"] and a["diagnostic"]["sign_clipping_changed_count"]==0
    add("IP06",[r],"El método de punto interior terminó por límite de tiempo tras 61 iteraciones. El valor observado sólo motivó la recuperación racional de los dos controles posteriores.",dict(raw=a["diagnostic"]["raw_J"],iterations=61),kind="diagnóstico numérico histórico con límite de tiempo")
    for key in ["IP07","IP08"]:
        r,a=read(key,"P6OR")
        assert a["independent_mathematical_audit_passed"] and Fraction(a["original_t_exact"])==Fraction(57,500000000)
        assert Fraction(a["paid_t0_mass_loss_exact"])==Fraction(1,50000)
        assert Fraction(a["paid_t0_all5651_slacks_at_least_exact"])==Fraction(1,100000)
        assert min(Fraction(a["original_positive_margin_exact"]),Fraction(a["paid_t0_positive_margin_exact"]))>0
        add(key,[r],("Separa el perfil bajo los coeficientes del adjunto que incluye t=57/500000000." if key=="IP07" else
            "El adjunto con t=0 paga masa 1/50000 y todas las 5.651 holguras quedan al menos en 1/100000.")+" El expediente estudia una fibra con siete coordenadas fijas.",dict(original_margin=a["original_positive_margin_exact"],paid_margin=a["paid_t0_positive_margin_exact"]))
    r,a=read("IP13","P6AXR")
    assert len(a["cases"])==len(a["coordinate_order9"])==9 and Fraction(a["union_parameter_volume_ratio_to_baseline_exact"])==52
    assert a["union_only_no_product_envelope"] and Fraction(a["product_bound_exact"])<0
    add("IP13",[r],"Unión de nueve cajas que ensanchan una coordenada cada vez, a todas las alturas con la misma guarda de concavidad. El factor 52 compara volúmenes de parámetros con la caja de partida.",dict(volume_factor=52,coordinates=a["coordinate_order9"],failed_product_bound=a["product_bound_exact"]))
    return out
