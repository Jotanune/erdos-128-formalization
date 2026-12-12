import Selection.Transfer

/- The original optimization problem over the closed simplex. -/
namespace L128.Bound23
open Erdos128
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {T : ℝ}

def beta (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  sInf (energy G '' {f | PhysicalHalf w f})

theorem compact (w : V → ℝ) : IsCompact {f | PhysicalHalf w f} := by
  have eq : {f | PhysicalHalf w f} =
      Set.Icc (0 : V → ℝ) w ∩ {f : V → ℝ | ∑ v, f v = 1/2} := by
    ext f
    simp only [PhysicalHalf, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun h=>⟨⟨fun i=>(h.1 i).1,fun i=>(h.1 i).2⟩,h.2⟩,
      fun h=>⟨fun i=>⟨h.1.1 i,h.1.2 i⟩,h.2⟩⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq totalMass_continuous continuous_const)

theorem minimum (G : SimpleGraph V) (hw : Normalized w) :
    ∃ f, PhysicalHalf w f ∧ energy G f = beta G w ∧
        ∀ g, PhysicalHalf w g → energy G f ≤ energy G g := by
  have hn : {f | PhysicalHalf w f}.Nonempty :=
    ⟨proportionalHalf w,proportionalHalf_feasible hw⟩
  obtain ⟨f,hf,hm⟩ := (compact w).exists_isMinOn hn (energy_continuous G).continuousOn
  have hl : ∀ b ∈ energy G '' {f | PhysicalHalf w f}, energy G f ≤ b := by
    rintro _ ⟨g,hg,rfl⟩
    exact hm hg
  exact ⟨f,hf,le_antisymm (le_csInf (hn.image _) hl)
    (csInf_le ⟨_,hl⟩ ⟨f,hf,rfl⟩), fun _ hg=>hm hg⟩

theorem strict_iff (G : SimpleGraph V) (hw : Normalized w) (T : ℝ) :
    beta G w < T ↔ HasCheapHalf G w T := by
  obtain ⟨f,hf,hb,hm⟩ := minimum G hw
  constructor
  · intro h
    exact ⟨f,hf,hb.trans_lt h⟩
  · rintro ⟨g,hg,he⟩
    exact hb.symm.trans_lt ((hm g hg).trans_lt he)
end
end L128.Bound23
#check L128.Bound23.minimum
#print axioms L128.Bound23.minimum
#print axioms L128.Bound23.strict_iff
