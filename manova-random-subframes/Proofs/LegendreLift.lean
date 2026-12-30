module

public import Proofs.LegendreFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Legendre
open ZMod
variable {N m d : ℕ} [Fact N.Prime]
local notation "K" => ZMod N
local notation "ψ" => ZMod.stdAddChar

def point (t : K) := (2+t+t⁻¹)/4
def height (t : K) := (t-t⁻¹)/4
def line (v u : K) := 2*v-1+2*u

theorem point_fiber (h2 : (2:K)≠0) (v : K) :
    (fiber (univ.erase 0) point v).card =
      ({u : K | u^2=v*(v-1)}:Set K).toFinset.card := by
  have h4 : (4:K)≠0 := by rw [show (4:K)=2*2 by norm_num];exact mul_ne_zero h2 h2
  have he (u : K) (hu : u^2=v*(v-1)) : line v u * (2*v-1-2*u)=1 := by
    unfold line;linear_combination -4*hu
  have hi (u : K) (hu : u^2=v*(v-1)) : (line v u)⁻¹=2*v-1-2*u :=
    inv_eq_of_mul_eq_one_right (he _ hu)
  refine card_bij' (fun t _ => height t) (fun u _ => line v u) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht,hv⟩ := mem_filter.mp ht
    have hh := (mem_erase.mp ht).1
    rw [Set.mem_toFinset,Set.mem_ofPred,←hv]
    unfold height point
    field_simp
    ring
  · intro u hu
    rw [Set.mem_toFinset,Set.mem_ofPred] at hu
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨left_ne_zero_of_mul_eq_one (he _ hu),mem_univ _⟩,?_⟩
    rw [point,hi _ hu,div_eq_iff h4,line]
    ring
  · intro t ht
    have hh := (mem_erase.mp (mem_filter.mp ht).1).1
    rw [←(mem_filter.mp ht).2,line,point,height]
    field_simp
    ring
  intro u hu
  rw [Set.mem_toFinset,Set.mem_ofPred] at hu
  rw [height,hi _ hu,div_eq_iff h4,line]
  ring

def χ (x : K) : ℂ := quadraticChar K x
def f (x : K) := χ x*χ (x-1)

theorem point_count (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (v : K) :
    ((fiber (univ.erase 0) point v).card:ℂ)=1+f v := by
  rw [point_fiber h2,f,χ,χ,←Int.cast_mul,←map_mul,add_comm]
  exact_mod_cast quadraticChar_card_sqrts hc (v*(v-1))

theorem lift_sum (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (a : K) :
    (if a=0 then (N:ℂ) else 0)+FT f a = ∑ t ∈ univ.erase 0, ψ (point t * a) := by
  have hh := fiber_sum (univ.erase 0) point (fun v => ψ (v*a))
  simp only [nsmul_eq_mul,point_count h2 hc,add_mul,one_mul,sum_add_distrib] at hh
  have he : ∑ v, ψ (v*a) = if a=0 then (N:ℂ) else 0 := by
    simpa only [mul_comm a] using orth a
  rw [←hh,he]; rfl

theorem FT_zero (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) : FT (@f N _) 0 = -1 := by
  have hh := lift_sum h2 hc 0
  have hn := NeZero.pos N
  simp [ZMod.card,card_erase_of_mem,Nat.cast_sub (show 1≤N from hn)] at hh
  linear_combination hh

theorem lift_point {a t : ZMod N} (h2 : (2:K)≠0) (ha : a ≠ 0) (ht : t ≠ 0) :
    point (a/4*t)*a = a/2+(t⁻¹ + t*(a/4)^2) := by
  have h4 : (4:K)≠0 := by rw [show (4:K)=2*2 by norm_num];exact mul_ne_zero h2 h2
  unfold point
  field_simp [h4,h2,ha,ht]
  ring

theorem transform {a : ZMod N} (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (ha : a≠0) :
    FT f a = ψ (a/2)*FT reciprocal ((a/4)^2) := by
  have h4 : (4:K)≠0 := by rw [show (4:K)=2*2 by norm_num];exact mul_ne_zero h2 h2
  have hu := div_ne_zero ha h4
  have he := lift_sum h2 hc a
  rw [ite_eq_right ha,zero_add] at he
  rw [he,FT,mul_sum,←add_sum_erase _ _ (mem_univ (0:K))]
  simp only [reciprocal,ite_true,zero_mul,mul_zero,zero_add]
  symm
  refine sum_bij' (fun t _ => a/4*t) (fun t _ => (a/4)⁻¹*t) ?_ ?_ ?_ ?_ ?_
  · intro t ht; exact mem_erase.mpr ⟨mul_ne_zero hu (mem_erase.mp ht).1,mem_univ _⟩
  · intro t ht; exact mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hu) (mem_erase.mp ht).1,mem_univ _⟩
  · intro t _;exact inv_mul_cancel_left₀ hu t
  · intro t _;exact mul_inv_cancel_left₀ hu t
  intro t ht
  have ht' := (mem_erase.mp ht).1
  rw [ite_eq_right ht',lift_point h2 ha ht',psi_add,psi_add]

theorem FT_fourth (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) :
    ∑ a ∈ univ.erase (0:K), ‖FT f a‖^4 ≤ 6*(N:ℝ)^3 := by
  let g (a : K) := (a/4)^2
  let A (a : K) := ‖FT reciprocal a‖^4
  let U := univ.erase (0:K)
  have he (a : K) (ha : a ∈ U) : ‖FT f a‖^4 = A (g a) := by
    rw [transform h2 hc (mem_erase.mp ha).1,norm_mul,psi_norm,one_mul]
  have h4 : (4:K)≠0 := by rw [show (4:K)=2*2 by norm_num];exact mul_ne_zero h2 h2
  have hh (a) : (fiber U g a).card ≤ 2 := by
    refine fiber_card U g a (fun x => -x) ?_
    intro x _ y _ h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact Or.inl ((div_left_inj' h4).mp h)
    rw [←neg_div] at h
    exact Or.inr ((div_left_inj' h4).mp h)
  rw [sum_congr rfl he,←fiber_sum U g A]
  have hs : ∑ a, A a ≤ 3*(N:ℝ)^3 := kloosterman
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
  rw [mul_sum]
  exact sum_le_sum fun a _ => by
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh a) (by unfold A;positivity)

theorem chi_mul (a b : K) : χ (a*b) = χ a * χ b := by
  simp [χ,map_mul]

theorem chi_sq {a : ZMod N} (ha : a≠0) : χ a ^2 = 1 := by
  unfold χ;exact_mod_cast quadraticChar_sq_one ha

theorem chi_real (a : K) : conj (χ a) = χ a := by simp [χ]

def corr (i j a : K) := ∑ x, χ (x-i)*χ (x-j)*ψ (x*a)

theorem corr_eq (i j a : K) (h : j ≠ i) :
    corr i j a = ψ (i*a)*FT f ((j-i)*a) := by
  have hd := sub_ne_zero.mpr h
  rw [corr,←Equiv.sum_comp ((Equiv.mulLeft₀ (j-i) hd).trans (Equiv.addRight i)),FT,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change χ ((j-i)*x+i-i)*χ ((j-i)*x+i-j)*ψ (((j-i)*x+i)*a)=_
  rw [add_sub_cancel_right,show (j-i)*x+i-j=(j-i)*(x-1) by ring,chi_mul,chi_mul,
    show ((j-i)*x+i)*a=i*a+x*((j-i)*a) by ring,psi_add,f]
  linear_combination χ x * χ (x-1) * ψ (i*a) * ψ (x*((j-i)*a)) * chi_sq hd

theorem corr_zero (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (i j : K) (h : j ≠ i) :
    corr i j 0 = -1 := by simp [corr_eq i j 0 h,FT_zero h2 hc]

theorem corr_fourth (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (i a : K) :
    ∑ j ∈ univ.erase i, ‖corr i j a‖^4 ≤ 6*(N:ℝ)^3 := by
  by_cases ha : a=0
  · subst a
    rw [sum_congr rfl (fun j hj => show ‖corr i j 0‖^4 = 1 by
      rw [corr_zero h2 hc _ _ (mem_erase.mp hj).1]; simp),sum_const,nsmul_eq_mul,
      card_erase_of_mem (mem_univ i),card_univ,ZMod.card,mul_one]
    have hn : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    have hu : ((N-1:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    nlinarith [pow_le_pow_right₀ hn (show 1≤3 by decide)]
  refine le_trans (le_of_eq ?_) (FT_fourth h2 hc)
  refine sum_bij' (fun j _ => (j-i)*a) (fun u _ => u/a+i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_erase.mpr ⟨mul_ne_zero (sub_ne_zero.mpr (mem_erase.mp hj).1) ha,mem_univ _⟩
  · intro x hx
    exact mem_erase.mpr ⟨by simpa using div_ne_zero (mem_erase.mp hx).1 ha,mem_univ _⟩
  · intro j _;rw [mul_div_cancel_right₀ _ ha,sub_add_cancel]
  · intro x _;rw [add_sub_cancel_right,div_mul_cancel₀ _ ha]
  intro j hj
  rw [corr_eq _ _ _ (mem_erase.mp hj).1,norm_mul,psi_norm,one_mul]

end Legendre

end ManovaMoments
