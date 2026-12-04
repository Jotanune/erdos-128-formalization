import Cayley_OrbitCount
import Mathlib.Data.ZMod.Basic
open Finset
namespace SparseHalfSuite.Regular
noncomputable section
variable {G : Type} [Group G]

def Anchor (p : ℕ) (G : Type) [Group G] := {f : ZMod p→G // f 0=1}

def slotEquiv (p : ℕ) [NeZero p] : Anchor p G≃({i : ZMod p // i≠0}→G) where
  toFun f i := f.val i
  invFun x := ⟨fun i=>if h : i=0 then 1 else x ⟨i,h⟩,by simp⟩
  left_inv f := by apply Subtype.ext;funext i;by_cases z : i=0 <;> simp [z,f.property]
  right_inv x := by funext i;simp [i.property]

def rotate (p : ℕ) (u : ZMod p) (x : Anchor p G) : Anchor p G :=
  ⟨fun i=>(x.val u)⁻¹*x.val (u+i),by simp⟩

def cyclicAction (p : ℕ) : MulAction (Multiplicative (ZMod p)) (Anchor p G) where
  smul u := rotate p u.toAdd
  one_smul f := by apply Subtype.ext;funext i;change (f.val 0)⁻¹*f.val (0+i)=f.val i;simp [f.property]
  mul_smul u v x := by
    apply Subtype.ext;funext i
    change (x.val (u.toAdd+v.toAdd))⁻¹*x.val ((u.toAdd+v.toAdd)+i)=
      ((x.val v.toAdd)⁻¹*x.val (v.toAdd+u.toAdd))⁻¹*((x.val v.toAdd)⁻¹*x.val (v.toAdd+(u.toAdd+i)))
    simp [add_comm u.toAdd v.toAdd,add_assoc,mul_assoc]

theorem prime_element [Fintype G] {p : ℕ} (prime : Nat.Prime p) (divides : p∣Fintype.card G) :
    ∃ x : G,orderOf x=p := by
  classical
  letI : NeZero p := ⟨prime.ne_zero⟩
  let X := Anchor p G
  let Z := Multiplicative (ZMod p)
  letI : Fintype X := Fintype.ofEquiv _ (slotEquiv (G:=G) p).symm
  letI : MulAction Z X := cyclicAction p
  let a : X := ⟨fun _=>1,rfl⟩
  have fixed (g : Z) : g • a=a := by apply Subtype.ext;funext i;change (1:G)⁻¹*1=1;simp
  have order : Fintype.card Z=p^1 := by rw [Fintype.card_congr (Multiplicative.toAdd : Z≃ZMod p),ZMod.card,pow_one]
  have slots : Fintype.card {i : ZMod p // i≠0}=p-1 := by simp [Fintype.card_subtype_compl,ZMod.card]
  have total : Fintype.card X=(Fintype.card G)^(p-1) := by
    rw [Fintype.card_congr (slotEquiv (G:=G) p),Fintype.card_fun,slots]
  have exponent : 0<p-1 := by have := prime.two_le;omega
  have divX : p∣Fintype.card X := total ▸ divides.trans (dvd_pow_self _ exponent.ne')
  obtain ⟨f,non,all⟩ := second_fixed_point (G:=Z) prime order divX a fixed
  have multiply (u v : ZMod p) : f.val (u+v)=f.val u*f.val v := by
    have e := congrArg (fun y : X=>y.val v) (all (Multiplicative.ofAdd u))
    change (f.val u)⁻¹*f.val (u+v)=f.val v at e
    simpa [mul_assoc] using congrArg (fun t=>f.val u*t) e
  have powers (n : ℕ) : f.val (n:ZMod p)=(f.val 1)^n := by
    induction n with
    | zero => simp [f.property]
    | succ n ih => rw [Nat.cast_succ,multiply,ih,pow_succ]
  have period : (f.val 1)^p=1 := by rw [←powers,ZMod.natCast_self,f.property]
  have nz : f.val 1≠1 := by
    intro eq
    apply non;apply Subtype.ext;funext i
    change f.val i=1
    rw [←ZMod.natCast_zmod_val i,powers,eq,one_pow]
  exact ⟨f.val 1,(Nat.dvd_prime prime).mp (orderOf_dvd_of_pow_eq_one period) |>.resolve_left
    (fun z=>nz (orderOf_eq_one_iff.mp z))⟩

theorem two_power_size [Fintype G] {r : ℕ} (expG : ∀ g : G,g^(2^r)=1) : ∃ n : ℕ,Fintype.card G=2^n := by
  have primeDiv (p : ℕ) (prime : Nat.Prime p) (dv : p∣Fintype.card G) : p=2 := by
    obtain ⟨g,eq⟩ := prime_element prime dv
    have d := orderOf_dvd_of_pow_eq_one (expG g)
    rw [eq] at d;exact Nat.prime_eq_prime_of_dvd_pow prime Nat.prime_two d
  have reduce (m : ℕ) : 0<m → (∀ p,p.Prime → p∣m → p=2) → ∃ k,m=2^k := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro pos all
      by_cases endpt : m=1
      · exact ⟨0,endpt⟩
      obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd endpt
      obtain rfl := all p hp dv
      obtain ⟨v,hv⟩ := dv
      have small : v<m := by omega
      obtain ⟨k,eq⟩ := ih v small (by omega) (fun q h d=>all q h (d.trans (hv ▸ dvd_mul_left v 2)))
      exact ⟨k+1,by rw [hv,eq,pow_succ,Nat.mul_comm]⟩
  exact reduce _ Fintype.card_pos primeDiv

end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.prime_element
#print axioms SparseHalfSuite.Regular.two_power_size
