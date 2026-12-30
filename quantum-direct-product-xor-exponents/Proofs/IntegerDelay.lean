module

public import Proofs.SubsetWeights
public import Proofs.Subwords
public import Proofs.Taper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The integer endpoint. Reserve a random subset for the cheap polynomial.
The sum of the signed errors cancels all weights except the empty subset. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock.Timed
open Finset Layers
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F d : Vec X} {q n : ℕ}
    (C : Timed enc F d)

theorem integer_branches (hf : ∀ x,F x*F x=1) (hd : ∀ x,0 ≤ d x)
    (hq : 0 < q) (hb : ∀ x,d x ≤ q) :
    ∃ K : ℝ,0 < K ∧ ∀ n : ℕ,∀ s : Finset (Fin n),∃ R : ℝ,∃ f,
      0 < R ∧ R ≤ (q:ℝ)*n+1 ∧ Transition enc n (q*n) f ∧ ∀ w,
      (∏ i ∈ s,F (w i)*C.cheap (w i) q) *
        (1-K/(s.card+1:ℝ)^3*(∑ i ∈ sᶜ,F (w i)*C.cheap (w i) q)) ≤
        (∏ i,F (w i)) * f w * R := by
  obtain ⟨K,hK,ht⟩ := C.taper hf hd hq hb
  refine ⟨K,hK,fun n s => ?_⟩
  obtain ⟨R,f,hR,hR',hu,he⟩ := ht (sᶜ).card s.card
  have hh : (q-1)*s.card + (q*(sᶜ).card+s.card) = q*n := by
    have hc : (sᶜ).card+s.card = n := by simp
    have e := congrArg (q * ·) hc
    simp only [mul_add] at e
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left s.card hq
    omega
  have hi := (Transition.letters (p:=fun x => C.cheap x q) (C.cheap_transition hq) s).times (hu.select sᶜ)
  rw [hh] at hi
  refine ⟨R,_,hR,hR'.trans ?_,hi,fun w => ?_⟩
  · exact_mod_cast (show q*(sᶜ).card+s.card+1 ≤ q*n+1 by omega)
  rw [signs_split s w F (fun x => C.cheap x q),mul_assoc]
  have hw := he (select sᶜ w)
  rw [selected_sum _ _ (fun x => F x*C.cheap x q)] at hw
  exact mul_le_mul_of_nonneg_left hw
    (prod_nonneg fun i _ => C.cheap_nonneg _ (hf _) (hb _))

include C in
theorem integer_protocol (hf : ∀ x,F x*F x=1) (hd : ∀ x,0 ≤ d x)
    (hq : 0 < q) (hb : ∀ x,d x ≤ q) :
    ∃ B : ℝ,0 < B ∧ ∀ n : ℕ,0 < n → Real.exp (-B*third n) ∈ worstBias enc F q n := by
  obtain ⟨K,hK,hh⟩ := C.integer_branches hf hd hq hb
  refine ⟨(q:ℝ)+3+3*(K+1),by positivity,fun n hn => ?_⟩
  choose R f hR hb' ht he using hh n
  let a (s : Finset (Fin n)) := weight K s.card * R s
  have ha (s) : 0 < a s := mul_pos (weight_pos hK _) (hR s)
  have hs : 0 < ∑ s,a s := sum_pos (fun s _ => ha s) univ_nonempty
  have h₁ : ∑ s,a s ≤ Real.exp (((q:ℝ)+3+3*(K+1))*third n) := by
    calc
      _ ≤ ∑ s : Finset (Fin n),weight K s.card * (q*n+1:ℝ) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hb' _) (weight_pos hK _).le
      _ ≤ Real.exp (3*((K+1)*third n))*Real.exp ((q+3:ℝ)*third n) := by
        rw [← sum_mul]
        exact mul_le_mul (weight_sum hK n) (linear_exp (by positivity) hn) (by positivity) (by positivity)
      _ = _ := by rw [←Real.exp_add];congr 1;ring
  have hu := Transition.average ht (fun s => (ha s).le) hs
  refine ⟨_,two_way.mpr (hu.pad ?_),fun w => ?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith only [Nat.le_ceil ((q:ℝ)*n/2)]
  rw [neg_mul,Real.exp_neg,← mul_div_assoc,le_div_iff₀ hs]
  refine le_trans (show _ ≤ 1 from (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using h₁)) ?_
  rw [← charge_identity K (fun i => F (w i)*C.cheap (w i) q),mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_assoc (weight K _)]
  refine (mul_le_mul_of_nonneg_left (he s w) (weight_pos hK _).le).trans ?_
  unfold a;exact le_of_eq (by ring)

end DirectProduct.Clock.Timed
