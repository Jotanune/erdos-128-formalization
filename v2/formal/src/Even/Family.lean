import Even.Deck
import Even.Small0
import Even.Large3
import Even.Small4
import Even.Large6
import Even.Small7
import Even.Small9
import Even.Small19
import Even.Small29
import Even.Small39
namespace L128.Bound23.Even
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def proven (xs : List Kernel) : Prop := ∀ a ∈ xs, Kernel.Valid a
theorem start : proven [] := by simp [proven]
theorem push {x : Kernel} {xs : List Kernel} (hx : x.Valid) (h : proven xs) : proven (x::xs) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|hmem
  · exact hx
  · exact h a hmem
def d0 : Deck := catalogue 1 [k0]
theorem valid0 : d0.Valid := catalogue_valid (push good0 start)
def d2 : Deck := catalogue 2 [k1,k2]
theorem valid2 : d2.Valid := catalogue_valid (push good1 (push good2 start))
def d4 : Deck := catalogue 64 [k3,k4,k5,k6,k7,k8,k9]
theorem valid4 : d4.Valid := catalogue_valid (push good3 (push good4 (push good5 (push good6 (push good7 (push good8 (push good9 start)))))))
def d6 : Deck := catalogue 32768 [k10,k11,k12,k13,k14,k15,k16,k17,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,k28,k29,k30,k31,k32,k33,k34,k35,k36,k37,k38,k39,k40,k41,k42,k43,k44,k45,k46,k47]
theorem valid6 : d6.Valid := catalogue_valid (push good10 (push good11 (push good12 (push good13 (push good14 (push good15 (push good16 (push good17 (push good18 (push good19 (push good20 (push good21 (push good22 (push good23 (push good24 (push good25 (push good26 (push good27 (push good28 (push good29 (push good30 (push good31 (push good32 (push good33 (push good34 (push good35 (push good36 (push good37 (push good38 (push good39 (push good40 (push good41 (push good42 (push good43 (push good44 (push good45 (push good46 (push good47 start))))))))))))))))))))))))))))))))))))))
end L128.Bound23.Even
#print axioms L128.Bound23.Even.valid0
#print axioms L128.Bound23.Even.valid2
#print axioms L128.Bound23.Even.valid4
#print axioms L128.Bound23.Even.valid6
