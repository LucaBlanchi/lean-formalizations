module
public import Proofs.Tuple
public import Mathlib.FieldTheory.PrimitiveElement
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra


def Primitive (a : K) := ∀ x : K, x ≠ 0 → ∃ n : ℕ, a^n = x

theorem primitive (K : Type) [Field K] [Fintype K] :
    ∃ a : K, a ≠ 0 ∧ Primitive a := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨g,g.ne_zero,fun x hx => ?_⟩
  obtain ⟨n,e⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hx))
  dsimp only at e
  exact ⟨n,by rw [← Units.val_pow_eq_pow_val,e]; rfl⟩

omit [CharP K 2] [Fintype K] in
theorem Primitive.inverse {a : K} (h : Primitive a) : Primitive a⁻¹ := by
  intro x hx
  obtain ⟨n,e⟩ := h x⁻¹ (inv_ne_zero hx)
  exact ⟨n,by rw [inv_pow,e,inv_inv]⟩

open IntermediateField
theorem Primitive.degree {a : K} (h : Primitive a) :
    (minpoly F a).natDegree = Module.finrank F K := by
  apply (Field.primitive_element_iff_minpoly_natDegree_eq F a).mp
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · rw [hx]; exact zero_mem _
  obtain ⟨n,rfl⟩ := h x hx
  exact pow_mem (mem_adjoin_simple_self F a) _

theorem Primitive.ne {a : K} (h : Primitive a) (n : 3 ≤ Module.finrank F K) :
    1+a ≠ 0 := by
  intro e
  have t : a = 1 := by rw [← neg_eq_iff_add_eq_zero.mpr e,CharTwo.neg_eq]
  rw [← h.degree,t] at n
  simp at n; have u : (Polynomial.X - 1 : Polynomial F).natDegree ≤ 1 := by compute_degree!
  omega

theorem no_inverse {a : K} (h : Primitive a) (n : 3 ≤ Module.finrank F K)
    (f : K →+ K) (hi : Function.Injective f)
    (e : ∀ x, f (a*x) = a⁻¹*f x) : False := by
  have v (x : K) : f x = x⁻¹*f 1 := by
    by_cases z : x = 0
    · simp [z]
    obtain ⟨m,rfl⟩ := h x z
    clear z
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',e,ih,mul_inv,mul_assoc]
  have k : f 1 ≠ 0 := by rw [← map_zero f]; exact hi.ne one_ne_zero
  have r : (1+a)⁻¹ = 1+a⁻¹ := by
    apply mul_right_cancel₀ k
    rw [← v, map_add,add_mul,one_mul,v a]
  have l := h.ne n
  have z : a ≠ 0 := by
    intro z
    rw [← h.degree,z] at n; simp at n
  have q : Polynomial.aeval a (Polynomial.X^2+Polynomial.X+1 : Polynomial F) = 0 := by
    simp
    field_simp at r
    linear_combination -r
  have hh := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F a
    (by intro eq; have z' := congrArg (Polynomial.eval (0:F)) eq; simp at z') q)
  rw [h.degree] at hh
  have h2 : (Polynomial.X^2+Polynomial.X+1 : Polynomial F).natDegree ≤ 2 := by
    compute_degree!
  omega
end TwoProfiles
