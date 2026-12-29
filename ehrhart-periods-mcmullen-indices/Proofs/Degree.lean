module

public import Proofs.Profile
public import Proofs.Bundle
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EhrhartCaps
open Filter Polynomial
variable {d D : ℕ} {P : Set (Fin d → ℝ)} {Q : Polynomial ℚ}

theorem count_degree (hP : Polytope P D) (h0 : (0:Fin d → ℝ) ∈ P)
    (hD : 0 < D) (he : ∀ n : ℕ, L P (D*n) = Q.eval (↑(D*n:ℕ))) :
    Q.natDegree ≤ d := by
  obtain ⟨B,hB⟩ := bound_points hP.compact
  let R : Polynomial ℚ := Q.comp (C (D:ℚ) * X)
  let S : Polynomial ℚ := (C (2*B*D:ℚ)*X+1)^d
  have hd : R.natDegree = Q.natDegree := by
    unfold R;rw [natDegree_comp,natDegree_C_mul_X _ (by positivity),mul_one]
  have hs : S.natDegree ≤ d := by
    unfold S
    rw [natDegree_pow]
    have h := (natDegree_add_le (C (2*B*D:ℚ)*X) 1).trans
      (max_le_max_right _ natDegree_mul_le)
    have hh : (C (2*B*D:ℚ)*X+1).natDegree ≤ 1 := by simpa only [natDegree_C,natDegree_X,zero_add,natDegree_one,max_eq_left (Nat.zero_le _)] using h
    simpa using Nat.mul_le_mul_left d hh
  by_contra! h
  have hr : R ≠ 0 := by intro e;rw [e,natDegree_zero] at hd;omega
  have hh : S.degree < R.degree := by
    rw [degree_eq_natDegree hr]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (show S.natDegree < R.natDegree by omega))
  have hl := (S.div_tendsto_atTop_zero_of_degree_lt R hh).comp
    (tendsto_natCast_atTop_atTop (R:=ℚ))
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds zero_lt_one)).exists
  have er : R.eval (n:ℚ) = L P (D*n) := by
    rw [he];simp [R,eval_comp]
  have es : S.eval (n:ℚ) = ((2*B*(D*n)+1)^d : ℕ) := by
    simp only [S,eval_pow,eval_add,eval_one,eval_mul,eval_C,eval_X]
    push_cast;ring
  change S.eval (n:ℚ) / R.eval (n:ℚ) < 1 at hn
  rw [er,es,L] at hn
  have hn' : 0 < (points P (D*n)).ncard :=
    (Set.ncard_pos (hB _).1).mpr ⟨0,Grid.zero,0,h0,smul_zero _⟩
  have hlt := (div_lt_one (show (0:ℚ)<(points P (D*n)).ncard by positivity)).mp hn
  have hle := (hB (D*n)).2
  rw [Fintype.card_fin] at hle
  exact hlt.not_ge (by exact_mod_cast hle)

theorem fract_period {a k : ℕ} (ha : 0 < a) :
    (∀ n : ℕ, Int.fract ((↑(n+k:ℕ):ℚ)/a) = Int.fract ((n:ℚ)/a)) ↔ a ∣ k := by
  have hp : (a:ℚ) ≠ 0 := by positivity
  constructor
  · intro h
    have e := h 0
    simp only [zero_add,Nat.cast_zero,zero_div,Int.floor_zero, Int.cast_zero,sub_zero,Int.fract,Int.floor_div_natCast,
      Int.floor_natCast,← Int.natCast_ediv, Int.cast_natCast,sub_eq_zero] at e
    have he := (div_eq_iff hp).mp e
    exact ⟨k/a,by rw [mul_comm];exact_mod_cast he⟩
  · rintro ⟨k,rfl⟩ n
    rw [Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_left₀ _ hp,Int.fract_add_natCast]

theorem Formula.profile {p : ℕ → ℕ} {m : ℕ} (hf : Formula p P m)
    (hp : ∀ i < d, 0 < p i) (hm : 0 < m) : Profile p P := by
  obtain ⟨Q,hq,hl⟩ := hf
  let c (i n : ℕ) := Q.coeff i - if i < d then m * Int.fract ((n:ℚ)/(p i)) else 0
  refine ⟨c,fun n => ?_,by simp [c],fun i hi k => ?_⟩
  · rw [hl,eval_eq_sum_range' (Nat.lt_succ_iff.mpr hq),Finset.sum_range_succ,
      Finset.sum_range_succ (f:=fun i => c i n * (n:ℚ)^i),Finset.mul_sum]
    rw [show c d n = Q.coeff d by simp [c], add_sub_right_comm]
    congr 1
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [c,ite_eq_left (Finset.mem_range.mp hi)]
    ring
  · have hn : (m:ℚ) ≠ 0 := by positivity
    simpa [c,hi,hn] using fract_period (k:=k) (hp i hi)
end EhrhartCaps
