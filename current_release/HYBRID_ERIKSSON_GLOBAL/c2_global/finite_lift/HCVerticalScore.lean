import HCVerticalFlags
import HCReceiverAll
import HCLaneAll
import HCRanksDone

namespace HybridFiniteLift.HC.Vertical

open scoped BigOperators

def eventStream (q : Recipe) (d : Geometry) (edge : Nat) : List Events :=
  (own (owner q.rootCode)).map (makeEvents q d edge)

theorem own_nodup : ∀ k : Fin 38, (own k.val).Nodup := by
  set_option maxRecDepth 200000 in decide

theorem stream_price (q : Recipe) (hq : q∈actual) (d : Geometry) (edge : Nat) (h : Fin 410)
    (valid : classesComplete d) :
    ((eventStream q d edge).map (fun x => contribution x h)).sum =
      thinPrice q (classAt d h).val (readCode d.left h.val) (readCode d.right h.val) (edge.testBit h.val) := by
  let k := (classAt d h).val
  have nodup : (own (owner q.rootCode)).Nodup := own_nodup ⟨_,owner_range q hq⟩
  simp only [eventStream,List.map_map,Function.comp_def,event_price q hq d edge h valid]
  by_cases eq : (classAt d h).val = owner q.rootCode
  · simp only [eq,if_true,thinPrice,sparseList]
    exact (List.sum_toFinset _ nodup).symm
  · simp [eq,thinPrice,sparseList]

def track (events : List Events) (f : Events → Nat) := (events.map f).foldl addOne []
def allScores (events : List Events) (h : Fin 410) : Int :=
  320000 * (read (track events Events.mono) h.val : Int) - 29851 * (read (track events Events.marked) h.val : Int)
    + 289664 * (2*(read (track events Events.agree) h.val : Int) - (read (track events Events.marked) h.val : Int))

theorem track_sum (events : List Events) (f : Events → Nat) (h : Fin 410) :
    read (track events f) h.val = (events.map (fun e => ((f e).testBit h.val).toNat)).sum := by
  simp only [track,hits_exact,read,Nat.zero_add,List.map_map,Function.comp_def]

theorem total_score (events : List Events) (h : Fin 410) :
    (events.map (fun e => contribution e h)).sum = allScores events h := by
  simp only [allScores,track_sum]
  induction events with
  | nil => simp
  | cons e ls ih =>
    simp only [List.map_cons,List.sum_cons, Nat.cast_add]
    rw [ih]
    unfold contribution
    ring

theorem charged_group (q : Recipe) (hq : q∈actual) (d : Geometry) (a : Positions) (b : Fin 7)
    (h : Fin 410) (G : TFGraph Positions) (edges : Positions → Positions → Nat)
    (honest : ∀ i j,(edges i j).testBit h.val=G.edge i j)
    (ok : GeometryOK d edges a (otherSlot a b)) :
    profileTotal q (profileOf G (rootSlot a b) a (otherSlot a b)) =
      allScores (eventStream q d (edges a (otherSlot a b))) h := by
  obtain ⟨p,matched⟩ := geometry_paid d edges a b h G honest ok
  let k := classAt d h
  let m := coreMatrices.getD k.val 0
  let P := profileOf G (rootSlot a b) a (otherSlot a b)
  have reduced := physical_sparse_core q k.val m (all_core_valid k) (all_core_pairs k) allRankWords allPairLanes
    (allReceivers k q hq) (book_indices k) (readCode d.left h.val) (readCode d.right h.val) (G.edge a (otherSlot a b))
  have A := (profile_under_reindex q P p).symm.trans ((congrArg (profileTotal q) matched).trans reduced)
  have B := stream_price q hq d (edges a (otherSlot a b)) h ok.1
  rw [honest] at B
  exact A.trans (B.symm.trans (total_score _ _))

end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.charged_group

