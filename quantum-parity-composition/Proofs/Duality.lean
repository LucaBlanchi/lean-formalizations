module

public import Proofs.Extraction
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separating a strict sign cone from the low-degree subspace. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {B : Type} [Fintype B] {d : ℕ} (g : Cube B → Bool)

omit [Fintype B] in
theorem sign_cone : Convex ℝ {u | strict g u} := by
  intro x hx y hy a b ha hb he i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_left_comm (sign _)]
  rcases ha.eq_or_lt with h|h
  · have hb' : b = 1 := by linarith
    rw [← h,hb',zero_mul,zero_add,one_mul]
    exact hy i
  exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)

theorem open_cone : IsOpen {u | strict g u} := by
  change IsOpen {u : Vec (Cube B) | ∀ i, 0 < sign (g i)*u i}
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (continuous_const.mul (continuous_apply i))

theorem dual_cone (hd : ∀ u ∈ low B d, ¬ strict g u) :
    ∃ ψ : Vec (Cube B), dual ψ d ∧ ∀ y, ψ y * sign (g y) = |ψ y| := by
  obtain ⟨l,c,lt,ge⟩ := geometric_hahn_banach_open (sign_cone g) (open_cone g)
    (low B d).convex (Set.disjoint_left.mpr fun {v} hv he => hd _ he hv)
  have hc : c ≤ 0 := by simpa using ge 0 (low B d).zero_mem
  have van (v) (hv : v ∈ low B d) : l v = 0 := by
    by_contra hn
    have := ge _ ((low B d).smul_mem ((c-1)/l v) hv)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn] at this
    linarith
  let z := fun i => sign (g i)
  have neg : l z < 0 := lt_of_lt_of_le (lt z (by intro i;simp [z])) hc
  have coeff (i) : l (basis i) * sign (g i) ≤ 0 := by
    by_contra! h
    let a := -l z/(l (basis i)*sign (g i))
    have ha : 0 < a := div_pos (neg_pos.mpr neg) h
    have he : strict g (z + (a*sign (g i)) • basis i) := by
      intro j
      by_cases hj : j=i
      · subst j
        simp [basis,z,mul_add,mul_left_comm (sign _)]
        nlinarith [sign_mul (g i)]
      simp [basis,z,hj]
    have hs := (lt _ he).trans_le hc
    rw [map_add,map_smul,smul_eq_mul] at hs
    have eq : a * (l (basis i)*sign (g i)) = -l z := div_mul_cancel₀ _ h.ne'
    linarith
  let ψ := fun y => l (basis y) / l z
  have he (v) : inner ψ v = l v / l z := by
    have eq : v = ∑ i, v i • basis i := by ext;simp [Finset.sum_apply,basis]
    conv => rhs;rw [eq,map_sum]
    simp only [inner,ψ,div_eq_mul_inv,sum_mul,map_smul,smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hg (y) : ψ y * sign (g y) = |ψ y| := by
    have hp : 0 ≤ ψ y * sign (g y) := by
      unfold ψ
      rw [div_mul_eq_mul_div]
      exact div_nonneg_of_nonpos (coeff y) neg.le
    rw [← abs_of_nonneg hp,abs_mul,sign_abs,mul_one]
  refine ⟨ψ,⟨?_,fun v hv => by rw [he,van v hv,zero_div]⟩,hg⟩
  simp only [← hg]
  exact (he z).trans (div_self neg.ne)

theorem dual_exists : ∃ ψ : Vec (Cube B), dual ψ (td g) ∧ ∀ y, ψ y * sign (g y) = |ψ y| := by
  refine dual_cone g ?_
  intro v hv hs
  cases h : td g with
  | zero =>
    rw [h,low_zero,Submodule.mem_bot] at hv
    have := hs (fun _ => false)
    simp [hv] at this
  | succ k =>
    rw [h] at hv
    have ht : td g ≤ k := Nat.sInf_le (show k ∈ {n | ∃ u ∈ low B (n+1), strict g u} from ⟨v,hv,hs⟩)
    omega

end ParityComposition
