module

public import Proofs.Costs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Classical lower bound on a restriction with a flat Walsh spectrum.
No restriction is imposed on the order or repetition of tree queries. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset Real
open scoped Classical

structure Flat {V A : Type} [AddCommGroup V] (L : Form V) (f : Cube A → Bit) where
  input : V → V → Cube A
  perm : V → V
  extra : V → Bit
  inj : Function.Injective perm
  answer : ∀ a b, f (input a b) = extra a + L.dot (perm a) b
  raw : ∀ i, ∃ u v, ∀ a b, input a b i = L.dot u a + L.dot v b

namespace Flat

variable {V A : Type} [AddCommGroup V] [Fintype V] {L : Form V} {f : Cube A → Bit}
  (F : Flat L f) {p : Signal A} {q : ℕ}

def weight (u v a b : V) := sign (f (F.input a b) + (L.dot u a + L.dot v b))

def corr (p : Signal A) (u v : V) :=
  ∑ a, ∑ b, F.weight u v a b * p (F.input a b)

omit [Fintype V] in
theorem shifted (u v a b x y : V) : F.weight (u+x) (v+y) a b =
    F.weight u v a b * sign (L.dot x a + L.dot y b) := by
  simp only [weight,L.add,← sign_add]
  congr 1
  abel

theorem leaf (u v : V) (c : Bit) : |F.corr (fun _ => sign c) u v| ≤ Fintype.card V := by
  have aux (a : V) : (∑ b, F.weight u v a b * sign c) =
      sign (F.extra a + L.dot u a + c) * (if F.perm a = v then (Fintype.card V:ℝ) else 0) := by
    rw [← L.ortho,mul_sum]
    refine sum_congr rfl fun b _ => ?_
    unfold weight
    rw [F.answer]
    simp only [← sign_add]
    congr 1
    abel
  unfold corr
  simp only [aux]
  by_cases hv : ∃ a, F.perm a = v
  · obtain ⟨a,rfl⟩ := hv
    rw [sum_eq_single a]
    · simp [abs_mul]
    · intro b _ h
      rw [ite_eq_right (mt (fun e : F.perm b = F.perm a => F.inj e) h),mul_zero]
    simp
  simp [show ∀ a, F.perm a ≠ v from not_exists.mp hv]

theorem branch (u v : V) (i : A) (l r : Signal A) :
    ∃ x y, F.corr (fun z => if z i = 0 then l z else r z) u v =
        (F.corr l u v + F.corr l (u+x) (v+y) +
          F.corr r u v - F.corr r (u+x) (v+y))/2 := by
  obtain ⟨x,y,h⟩ := F.raw i
  refine ⟨x,y,?_⟩
  simp only [corr,← sum_add_distrib,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [F.shifted,← h]
  split <;> rename_i hh <;> simp only [sign,hh,ite_true,ite_false] <;> ring

theorem deterministic (h : Tree A q p) (u v : V) :
    |F.corr p u v| ≤ 2^q * Fintype.card V := by
  induction h generalizing u v with
  | leaf q c =>
    exact (F.leaf u v c).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num)))
  | @query q p r i _ _ ih ih' =>
    obtain ⟨x,y,e⟩ := F.branch u v i p r
    rw [e,pow_succ]
    have a := abs_le.mp (ih u v)
    have b := abs_le.mp (ih (u+x) (v+y))
    have c := abs_le.mp (ih' u v)
    have d := abs_le.mp (ih' (u+x) (v+y))
    apply abs_le.mpr
    constructor <;> linarith

theorem randomized (h : classical A q p) (u v : V) :
    F.corr p u v ≤ 2^q * Fintype.card V := by
  unfold classical at h
  induction h with
  | pure hp => exact (le_abs_self _).trans (F.deterministic hp u v)
  | @average I inst w hw he p alg ih =>
    have e : F.corr (fun x => ∑ i, w i*p i x) u v = ∑ i, w i*F.corr (p i) u v := by
      unfold corr
      simp only [mul_sum]
      rw [sum_comm (f:=fun i a => ∑ b, w i*(F.weight u v a b*p i (F.input a b)))]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => mul_left_comm _ _ _
    rw [e]
    have h := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (ih i) (hw i)
    rwa [← sum_mul,he,one_mul] at h

include F in
theorem bias {b : ℝ} (h : feasible (classical A) f q b) :
    (Fintype.card V:ℝ)*b ≤ 2^q := by
  obtain ⟨hb,_,p,hp,h⟩ := h
  have e : (∑ _a : V, ∑ _b : V, b) ≤ F.corr p 0 0 := by
    refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
    simp only [weight,L.zero,add_zero]
    exact h _
  simp only [sum_const,card_univ,nsmul_eq_mul] at e
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card V:ℝ))
  rw [mul_comm _ ((2:ℝ)^q)]
  exact e.trans (F.randomized hp _ _)

include F in
theorem lower [Fintype A] : logb 2 (Fintype.card V) ≤ cost (classical A) f := by
  refine lower_cost (classical_admits _) ?_
  intro q b h
  have hp := h.1
  have e := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity) (F.bias h)
  rw [logb_mul (by positivity) hp.ne',← Real.rpow_natCast,Real.logb_rpow (by norm_num)
    (by norm_num)] at e
  rw [budget,logb_div one_ne_zero hp.ne',logb_one]
  linarith

end Flat
end WeakQueries
