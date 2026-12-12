import Projection.View
import Projection.Books

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


structure Marker where
  site : ℕ
  left : ℕ
  right : ℕ
  permLeft : ℕ
  permRight : ℕ
def unpack (x : ℕ) : Marker :=
  ⟨x%2^96,(x >>> 96)%2^96,(x >>> 192)%2^96,(x >>> 288)%2^96,(x >>> 384)%2^96⟩

def sits (r m : ℕ) (ds : List ℕ) (g : Marker) :=
  ds.contains g.left && ds.contains g.right &&
  lifts r m g.site g.permLeft g.left false && lifts r m g.site g.permRight g.right true

def Markers (r m : ℕ) (xs : List Marker) (ds : List ℕ) : Prop :=
  design r m m (xs.map Marker.site)=true ∧ ∀ g∈xs,
  (g.left∈ds ∧ g.right∈ds) ∧ lifts r m g.site g.permLeft g.left false=true ∧
  lifts r m g.site g.permRight g.right true=true

variable {r m : ℕ} {a : List ℕ} {xs : List Marker} {ds : List ℕ}
theorem anchors (hd : design r m m a=true) (hs : xs.map Marker.site = a)
    (ht : xs.all (sits r m ds)=true) : Markers r m xs ds := by
  refine ⟨hs.symm ▸ hd,?_⟩
  intro g hg
  have hh:=List.all_eq_true.mp ht g hg
  simp only [sits,Bool.and_eq_true,List.contains_iff_mem] at hh
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

def charted (k : ℕ) (T : Book) (b : Family) (ds : List ℕ)
    (p : ℕ→ℕ→ℕ) (l u : ℕ) : Bool :=
  each (u-l) fun j=>let i:=l+j
                    ds.all fun d=>aligned k T (graph b i) d (p i d)

def Located (k : ℕ) (T : Book) (b : Family) (ds : List ℕ)
    (p : ℕ→ℕ→ℕ) (l u : ℕ) : Prop :=
  ∀ i,l≤i→i<u→∀ d∈ds,aligned k T (graph b i) d (p i d)=true

variable {k l t u : ℕ} {T : Book} {b : Family} {p : ℕ→ℕ→ℕ}

theorem located (h : charted k T b ds p l u=true) : Located k T b ds p l u := by
  intro i hl hu
  have he:=each_iff.mp h (i-l) (by omega)
  rw [Nat.add_sub_of_le hl] at he
  exact List.all_eq_true.mp he

theorem Located.join (h : Located k T b ds p l t) (f : Located k T b ds p t u) :
    Located k T b ds p l u := by
  intro i hl hu
  rcases lt_or_ge i t with he|he
  · exact h i hl he
  · exact f i he hu

theorem Witnessed.located {A : ℕ→Deck} (h : Witnessed k T b ds p A l u) :
    Located k T b ds p l u := fun i hl hu=>(h i hl hu).1

theorem grouped_marker (h : design r m m (xs.map Marker.site)=true)
    (f : (Fin (r+(m+m))→V)→ℝ) (x : Fin (r+(m+m))→V) (F : Marker→ℝ)
    (hf : ∀ g ∈ xs,∀ σ : Sym (r+(m+m)),(∀ i,(σ i).val=pos g.site i.val) →
        F g=grouped r m m f (fun i=>x (σ i))) :
    (xs.map F).sum=sym f x := by
  obtain ⟨rep,e,hr,he⟩:=design_equiv h
  unfold sym
  rw [←e.sum_comp,Fintype.sum_prod_type,Price.map_sum_get]
  have hlen : xs.length=(xs.map Marker.site).length := by simp
  apply Fintype.sum_equiv (finCongr hlen)
  intro i
  rw [hf (xs.get i) (xs.get_mem i) (rep (finCongr hlen i)) (by
       intro j;rw [hr];simp)]
  simp only [grouped,he,Equiv.trans_apply]

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.anchors
#print axioms L128.Bound23.Price.Projection.located
#print axioms L128.Bound23.Price.Projection.Located.join
#print axioms L128.Bound23.Price.Projection.Witnessed.located
#print axioms L128.Bound23.Price.Projection.grouped_marker
