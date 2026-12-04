import Main_RepairedShorePrices
open Finset R3Spectral
namespace SparseHalfSuite.RepairedPhysical
open SparseHalfSuite.CriticalControls
noncomputable section

def shoreWeight (B : Finset Site) (i : Site) : ℝ := if i∈B then caps graph i else 0
def residualWeight (S : Finset Site) (i : Site) : ℝ := if i∈S then 0 else caps graph i

theorem cast_occupied (S : Finset Site) (i : Site) :
    (occupied S i:ℝ)=shoreWeight S i ∧ (remaining S i:ℝ)=residualWeight S i := by
  by_cases h : i∈S <;> simp [shoreWeight,residualWeight,occupied,remaining,caps,h]

theorem real_components (S B : Finset Site) (m : ℝ) :
    let s:=∑ i,shoreWeight S i
    let k:=s/(2*∑ i,shoreWeight B i)
    let w:=residualWeight S
    let base:=(49/2000:ℝ)*(1-s)^2+k^2*energy (adjacency graph) (shoreWeight B)
    let cross:=k*form (adjacency graph) (shoreWeight B) w
    oldBill S B=base+cross ∧
    halfBill S B m=base+cross/2+(∑ i,w i*|row (adjacency graph) w i-m|)/4 := by
  have massQ (T : Finset Site) : (shoreMass T:ℝ)=∑ i,shoreWeight T i := by
    simp only [shoreMass,Rat.cast_sum,fun i=>(cast_occupied T i).1]
  have en : (bill graph (occupied B):ℝ)=energy (adjacency graph) (shoreWeight B) := by
    rw [real_bill];exact congrArg (energy (adjacency graph)) (funext fun i=>(cast_occupied B i).1)
  have degree (i : Site) : (residualDegree S i:ℝ)=row (adjacency graph) (residualWeight S) i := by
    simp only [residualDegree,row,adjacency,Rat.cast_sum,Rat.cast_mul,fun j=>(cast_occupied S j).2]
    rfl
  have cut : (rationalForm graph (occupied B) (remaining S):ℝ)=form (adjacency graph) (shoreWeight B) (residualWeight S) := by
    simp only [rationalForm,form,Rat.cast_sum,Rat.cast_mul,fun i=>(cast_occupied B i).1,
      fun i=>(cast_occupied S i).2,adjacency,row]
  dsimp only
  simp only [oldBill,halfBill,baseCost,crossing,slope,spread,Rat.cast_sum,Rat.cast_pow,Rat.cast_mul,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_add,Rat.cast_sub,Rat.cast_one,massQ,en,cut,degree,
    fun i=>(cast_occupied S i).2,and_self]

end
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.cast_occupied
#print axioms SparseHalfSuite.RepairedPhysical.real_components
