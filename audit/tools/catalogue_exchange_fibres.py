"""Audit the sixteen distinct finite support-separation witnesses in the archive."""
import json,re
from fractions import Fraction
from catalogue_selected_support import archived
from census import OUT

def exchange_fibres():
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    out={}
    for n in range(1,17):
        suffix=f"{n:02}"
        key="EXF"+suffix
        card=cards["checkpoint/"+key]
        fields=card["statement_fields"]
        refs={x["id"]:x for x in card["listed_sources"] if "id" in x}
        def fetch(letter):
            ref=refs["EF"+suffix+letter]
            rows=archived(ref["lote"],ref["ruta"],ref["sha256"],ref["bytes"])
            return ref,json.loads("\n".join(s for _,s in rows))
        primary,v=fetch("V")
        review,a=fetch("A")
        size=a["finite_pool_size"]
        assert f"esas {size} leyes" in fields["consecuencia"]
        if n<16:
            assert v["cycle"]==a["cycle"]==n and v["pool_size"]==size==6+n
            assert v["finite_pool_support_negative_exact"] and v["new_positive_law"] and not v["any_q_strict_separator"]
            assert v["support_sha256"]==refs["EF"+suffix+"S"]["sha256"]
            assert v["oracle_sha256"]==refs["EF"+suffix+"O"]["sha256"]
            assert a["all76326_probabilities5651_marginals35052_links_exact"] and a["all4144_guard_weights_nonnegative_rational"]
            assert a["fixed_support_all_q_probability_fiber_obstruction"] and a["no_new_region_excluded"]
            assert a["no_graph_or_full_hierarchy_feasibility_claim"]
            pool=a["all_pool_values_negative_by_direct_traces_and_localizers"]
            positive=a["positive_new_support_value_exact"]
            assert Fraction(positive)==Fraction(v["positive_support_exact"])
            rows=a["all_probability_coefficients_and_q_rows_exact"]
            assert all(x["all6222_35052_5651_coefficients_exact"] and not x["separator"] for x in rows)
            q=[x["value_exact"] for x in rows]
        else:
            assert v["law_count"]==size==16 and v["new_positive_law"] and not v["any_strict_q_separator"]
            assert a["fixed_extra_support_cannot_separate_target_for_any_q_in_current_envelope"]
            assert a["all_probability_marginal_and_link_checks_exact"] and a["no_full_PSD_extension_graph_or_region_exclusion_claim"]
            assert a["restored_law_all4144_guards_nonnegative_but_four_PSD_exactly_fail"]
            pool=a["finite_pool_values_exact"]
            positive=a["new_positive_support_value_exact"]
            assert Fraction(positive)==Fraction(v["positive_support_value_exact"])
            q=a["all_q_rows_exact_and_positive"]
        assert len(pool)==size and all(Fraction(x)<0 for x in pool.values())
        assert len(q)==4 and all(Fraction(x)>0 for x in q) and Fraction(positive)>0
        out[key]=dict(disposition="barrera de separación sobre una familia finita de leyes formales",
            primary_member=primary["ruta"],primary_archive=primary["lote"],primary_sha256=primary["sha256"],
            review_member=review["ruta"],review_archive=review["lote"],review_sha256=review["sha256"],
            original_hypotheses=fields["hipotesis"],original_conclusion=fields["consecuencia"],
            original_limit=fields["limitaciones"],pool_size=size,largest_finite_value=str(max(map(Fraction,pool.values()))),
            new_positive_exact=positive,four_q_row_values=q,public_theorem_mapping=False,
            location_note=f"El funcional asociado a esta ficha es negativo en las {size} leyes de partida y positivo sobre su nueva ley. Las cuatro evaluaciones racionales son positivas. La obstrucción afecta a ese separador y a la fibra de probabilidades especificada; la realizabilidad gráfica sigue separada.")
    return out
