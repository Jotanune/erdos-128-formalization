"""Link all 867 incoming leaves to their original physical boxes, including both quota branches."""
from colored_receipt_boxes import run
from colored_physical_closure import BASE,NS,identifiers
from colored_exact_contraction import sha

def source():
    tab=run(); groups=tab["groups"]
    indices={n:i for i,(n,_) in enumerate(identifiers())}
    imports=["import Main_ColoredFrozenFrontier"]+["import "+g["module"] for g in groups]
    lines=imports+["open Finset R3Spectral","namespace "+NS,"open Cuts Minimum MaskCode PentagonGluing DegreeReduction","set_option maxRecDepth 8192",
        "variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]",
        "variable {S:Finset I} {w:V I} {x z L:ℝ}"]
    n=len(groups); labels=[f"{i:02}" for i in range(1,n+1)]
    def array(a):return "!["+ ",".join(a) +"]"
    for tag,g in zip(labels,groups):
        cells=[f"Group{tag}.cells{i:02}" for i in range((len(g["ordered_leaf_ids"])+23)//24)]
        cat=" ++ ".join(cells)
        lines.append(f"def allocated{tag}:List WindowBox:="+cat)
        lines.append(f"theorem allocated{tag}_covers : allocated{tag}.all (fun c=>boxCover c Group{tag}.parent)=true:=by")
        lines.append("  simp only [allocated"+tag+",List.all_append,"+",".join(k+"_included" for k in cells)+",Bool.and_self]")
    lines+=[f"def allocatedCells:Fin {n}→List WindowBox:="+array(["allocated"+t for t in labels]),
            f"def allocatedParent:Fin {n}→WindowBox:="+array([f"Group{t}.parent" for t in labels]),
            "theorem allocated_covers (g:Fin 15): (allocatedCells g).all (fun c=>boxCover c (allocatedParent g))=true:=by",
            "  fin_cases g",*["  · exact allocated"+t+"_covers" for t in labels]]
    index=lambda g,side:next((indices[r["id"]] for r in g["proofs"] if r["regime"] in (side,"any")))
    for mode in ("small","large"):
        lines.append("def allocated"+mode.title()+":Fin 15→Fin 17:="+array([str(index(g,mode)) for g in groups]))
    lines+=["theorem physical_allocations (g:Fin 15):",
            "  (gateRegion (allocatedParent g)=originalRegions (allocatedSmall g) ∧",
            "    ((assignedBranch (allocatedSmall g))=.either ∨ (assignedBranch (allocatedSmall g))=.small)) ∧",
            "  (gateRegion (allocatedParent g)=originalRegions (allocatedLarge g) ∧",
            "    ((assignedBranch (allocatedLarge g))=.either ∨ (assignedBranch (allocatedLarge g))=.large)):=by",
            "  fin_cases g <;> decide +kernel",
            "theorem allocate_original (h:FrontierPoint E S w x z L) (g:Fin 15) (leaf:WindowBox)",
            "    (member:leaf∈allocatedCells g) (point:inWindow (coord4 x z (insideCost (matrixOf E) w S) L) leaf):",
            "    ∃ i:Fin 17,CutInstance i E S w x z L:=by",
            "  have hbox:=covers_points (List.all_eq_true.mp (allocated_covers g) leaf member) point",
            "  obtain ⟨⟨sm,bs⟩,⟨lg,bl⟩⟩:=physical_allocations g",
            "  rcases le_total (value w (majorityMark (matrixOf E) w S)) (1/2-value w S) with a|b",
            "  · refine ⟨allocatedSmall g,h.attach _ sm hbox ?_⟩; rcases bs with u|u <;> rw [u]",
            "    · trivial","    · exact a",
            "  · refine ⟨allocatedLarge g,h.attach _ lg hbox ?_⟩; rcases bl with u|u <;> rw [u]",
            "    · trivial","    · exact b",
            "end "+NS]
    out=["allocated"+tag+"_covers" for tag in labels]+["allocated_covers","physical_allocations","allocate_original"]
    return "\n".join(lines+["#print axioms "+NS+"."+k for k in out])+"\n"
if __name__=="__main__":
    p=BASE/"lean_suite/Main_ColoredLeafAllocation.lean";p.write_text(source(),encoding="utf-8",newline="\n");print(sha(p))
