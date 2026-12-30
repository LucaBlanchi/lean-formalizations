module

public import Proofs.Definitions
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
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

theorem psi_norm (a : K) : ‖ψ a‖ = 1 := by rw [stdAddChar_apply];exact Circle.norm_coe _

theorem psi_add (a b : K) : ψ (a+b)=ψ a*ψ b := (stdAddChar.map_add_eq_mul ..)
theorem psi_neg (a : K) : ψ (-a)=conj (ψ a) := by
  rw [←Complex.inv_eq_conj (psi_norm _)]
  apply eq_inv_of_mul_eq_one_left
  rw [←psi_add];simp

theorem orth (a : K) : ∑ t : K, ψ (a*t) = if a=0 then (N:ℂ) else 0 := by
  by_cases h : a=0
  · simp [h,ZMod.card]
  rw [ite_eq_right h]
  exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)

def FT (f : K → ℂ) (a : K) := ∑ t, f t*ψ (t*a)

theorem char_prod (a b s : K) :
    ψ (a*s)*conj (ψ (b*s)) = ψ ((a-b)*s) := by
  rw [←psi_neg,←psi_add,sub_mul,sub_eq_add_neg]

theorem parseval (f : K → ℂ) : ∑ a, ‖FT f a‖^2 = N*∑ a, ‖f a‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.sq_norm,
    ←Complex.mul_conj]
  have hh (a) : FT f a * conj (FT f a) =
      ∑ i, ∑ j, (f i*conj (f j))*ψ ((i-j)*a) := by
    rw [FT,map_sum,sum_mul]
    simp only [mul_sum,map_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [←char_prod];ring
  simp_rw [hh]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp [←mul_sum,orth,sub_eq_zero,mul_ite,eq_comm]
  ring

def fiber (S : Finset K) (f : K → K) (a : K) := S.filter fun x => f x=a

theorem fiber_sum (S : Finset K) (f : K → K) {M : Type} [AddCommMonoid M] (g : K → M) :
    ∑ a, (fiber S f a).card • g a = ∑ x ∈ S, g (f x) := by
  have he (a) : (fiber S f a).card • g a = ∑ x ∈ S, if f x=a then g a else 0 := by
    rw [←sum_filter,sum_const];rfl
  simp_rw [he]
  rw [sum_comm]
  simp

omit [Fact N.Prime] in
theorem fiber_card (S : Finset K) (f : K → K) (a : K) (g : K → K)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x=f y → x=y ∨ x=g y) :
    (fiber S f a).card ≤ 2 := by
  rcases (fiber S f a).eq_empty_or_nonempty with hh|⟨y,hy⟩
  · simp [hh]
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  have hs : fiber S f a ⊆ {y,g y} := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    simpa using h x hx y hy (hx'.trans he.symm)
  exact (card_le_card hs).trans ((card_insert_le ..).trans (by simp))

theorem fiber_total (S : Finset K) (f : K → K) :
    (∑ a, ((fiber S f a).card:ℝ)) ≤ N := by
  have hh := fiber_sum S f (fun _ => (1:ℝ))
  simp only [nsmul_eq_mul,mul_one,sum_const] at hh
  rw [hh]
  exact_mod_cast S.card_le_univ.trans_eq (ZMod.card _)

def conv (f : K → ℂ) (r : K) := ∑ x, f x*f (r-x)

theorem FT_conv (f : K → ℂ) (a : K) : FT (conv f) a = FT f a^2 := by
  rw [FT,FT,sq,sum_mul]
  simp only [conv,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [←Equiv.sum_comp (Equiv.addRight x),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right,add_mul,psi_add]
  ring

theorem fourth (f : K → ℂ) : ∑ a, ‖FT f a‖^4 = N*∑ a, ‖conv f a‖^2 := by
  rw [←parseval]
  refine sum_congr rfl fun i _ => ?_
  rw [FT_conv,norm_pow,←pow_mul]

theorem fiber_energy (S : Finset K) (f g : K → K)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x=f y → x=y ∨ x=g y) :
    ∑ a, ‖∑ x ∈ S, ψ (f x*a)‖^2 ≤ 2*(N:ℝ)^2 := by
  let c := fun z => ((fiber S f z).card:ℂ)
  have he (a) : ∑ x ∈ S, ψ (f x*a) = FT c a := by
    simpa [FT,c] using (fiber_sum S f (fun u => ψ (u*a))).symm
  simp_rw [he]
  rw [parseval]
  have hh (z) : ‖c z‖^2 ≤ 2*((fiber S f z).card:ℝ) := by
    have hh : ((fiber S f z).card:ℝ) ≤ 2 := by exact_mod_cast fiber_card S f z g h
    simpa [c,sq] using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
  have hx := sum_le_sum (s:=univ) fun z _ => hh z
  rw [←mul_sum] at hx
  exact (mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left
    (fiber_total S f) (by norm_num))) (Nat.cast_nonneg _)).trans_eq (by ring)

def reciprocal (t : K) := if t=0 then (0:ℂ) else ψ (t⁻¹)

theorem recip_zero : ‖conv (@reciprocal N _) 0‖ ≤ N := by
  refine (norm_sum_le ..).trans ?_
  have he (x : K) : ‖reciprocal x * reciprocal (0-x)‖ ≤ 1 := by
    by_cases h : x=0 <;> simp [h,reciprocal]
  simpa [ZMod.card] using sum_le_sum (s:=univ) (fun x _ => he x)

def both (N : ℕ) [Fact N.Prime] := ((univ : Finset (ZMod N)).erase 0).erase 1

theorem recip_conv {t : ZMod N} (ht : t ≠ 0) :
    conv reciprocal t = ∑ x ∈ both N, ZMod.stdAddChar (((x : ZMod N)*(1-x))⁻¹*t⁻¹) := by
  rw [conv]
  rw [←Equiv.sum_comp (Equiv.mulLeft₀ t ht)]
  have he : both N = univ.filter (fun x : K => x≠0 ∧ x≠1) := by
    ext x; simp [both,and_comm]
  rw [he,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  change reciprocal (t*x)*reciprocal (t-t*x)=_
  by_cases hx : x=0
  · simp [hx,reciprocal]
  by_cases hy : x=1
  · simp [hy,reciprocal]
  have hw : t-t*x = t*(1-x) := by ring
  have hh := sub_ne_zero.mpr (Ne.symm hy)
  rw [hw,reciprocal,reciprocal,ite_eq_right (mul_ne_zero ht hx),
    ite_eq_right (mul_ne_zero ht hh),←psi_add,ite_eq_left ⟨hx,hy⟩]
  congr 1
  field_simp
  ring

theorem both_fiber (x : K) (y : K) (h : (x*(1-x))⁻¹=(y*(1-y))⁻¹) :
    x=y ∨ x=1-y := by
  rw [_root_.inv_inj] at h
  have hh : (x-y)*(x-(1-y))=0 := by linear_combination -h
  rwa [mul_eq_zero,sub_eq_zero,sub_eq_zero] at hh

theorem kloosterman : ∑ a : K, ‖FT reciprocal a‖^4 ≤ 3*(N:ℝ)^3 := by
  let R (s : K) := ‖∑ x ∈ both N, ψ ((x*(1-x))⁻¹*s)‖^2
  have he : ∑ s, R s ≤ 2*(N:ℝ)^2 :=
    fiber_energy (both N) (fun x => (x*(1-x))⁻¹) (fun y => 1-y)
      (fun x _ y _ => both_fiber x y)
  have hh : ∑ x ∈ univ.erase (0:K), ‖conv reciprocal x‖^2 ≤ 2*(N:ℝ)^2 := by
    have hu : ∑ x, R x⁻¹ = ∑ x, R x := Equiv.sum_comp (Equiv.inv K) R
    rw [sum_congr rfl fun x hx => show ‖conv reciprocal x‖^2 = R x⁻¹ by
      rw [recip_conv (mem_erase.mp hx).1]]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (hu.trans_le he)
  rw [fourth,←add_sum_erase _ _ (mem_univ (0:K))]
  have hz := pow_le_pow_left₀ (norm_nonneg _) (recip_zero (N:=N)) 2
  exact (mul_le_mul_of_nonneg_left (add_le_add hz hh) (Nat.cast_nonneg _)).trans_eq (by ring)

end Legendre

end ManovaMoments
