module

public import Proofs.Single.Relator

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
open Power Covers
variable {J R H K : Type} [Group H] [Field K]
open Double
open Finset
variable [Fintype J]
variable (w : FreeGroup R) (σ : Letters J R → H)

theorem span (K : Type) [Field K] (j : J) :
    σ (.inl (handle j true)) ∈ differences (delta w K σ).range := by
  let W := (delta w K σ).range
  let a := σ (.inl (pin true))
  let b := σ (.inl (pin false))
  let t (j : J) (c : Bool) := σ (.inl (handle j c))
  have hm := two_handles W a b (by
    intro x y
    refine ⟨patch x y 0,?_⟩
    rw [local_delta]
    have he := empty_series t 0 univ.toList (by intros; rfl : ∀ j ∈ _, ∀ b, (0 : J → Bool → H → K) j b = 0)
    change _ + translate _ (series t (0 : J → Bool → H → K) univ.toList).fibre = _
    rw [he,show ∀ x : H, translate x (0:H→K) = 0 from fun _ => rfl,add_zero])
  have hc : Power.comm a b ∈ differences W := by
    unfold Power.comm; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hm.1 hm.2)
      (Subgroup.inv_mem _ hm.1)) (Subgroup.inv_mem _ hm.2)
  apply move t W univ.toList (nodup_toList _) _ j (by simp) true
  intro d
  let z := (series t d univ.toList).fibre
  have hw : translate (Power.comm a b) z ∈ W := by
    refine ⟨patch 0 0 d,?_⟩
    rw [local_delta]
    have he : (Power.comm (⟨a,0⟩ : Lift K H) ⟨b,0⟩).fibre = 0 := by ext; simp [Power.comm]
    change (Power.comm (⟨a,0⟩ : Lift K H) ⟨b,0⟩).fibre + _ = _
    rw [he,zero_add]; rfl
  simpa [z] using W.add_mem (hc z) hw

variable {Q : Type} [Group Q] [Fintype H] (π : H →* Q) (hπ : Function.Surjective π)
    [NeZero (Fintype.card π.ker : K)]

theorem kill (hr : ∀ N : Subgroup H, (∀ j, σ (.inl (handle j true)) ∈ N) → π.ker ≤ N) :
    LinearMap.ker (Expr.push K π hπ) ≤ (delta w K σ).range := by
  intro f h
  rw [LinearMap.mem_ker] at h
  let W := (delta w K σ).range
  have he (k : π.ker) : f - translate k.val f ∈ W :=
    hr (differences W) (span w σ K) k.property f
  have E : f = (Fintype.card π.ker : K)⁻¹ • ∑ k : π.ker, (f - translate k.val f) := by
    funext x
    have H := right_sum π hπ x f
    rw [h,Pi.zero_apply] at H
    simp only [Pi.smul_apply,Finset.sum_apply,Pi.sub_apply,translate,sum_sub_distrib,
      sum_const,card_univ,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,smul_eq_mul,mul_sub,← H,sub_zero,
      ← mul_assoc,inv_mul_cancel₀ (NeZero.ne (Fintype.card π.ker : K)),one_mul]
  rw [E]
  exact W.smul_mem _ (W.sum_mem fun i _ => he i)

include hπ in
theorem cascade [Fintype Q] (hr : ∀ N : Subgroup H,
    (∀ j, σ (.inl (handle j true)) ∈ N) → π.ker ≤ N) :
    Module.finrank K (delta w K (π ∘ σ)).range + Fintype.card H =
      Module.finrank K (delta w K σ).range + Fintype.card Q := by
  have hh : Function.Surjective (Expr.push K π hπ) := fun f => ⟨_, Expr.push_pull π hπ f⟩
  have he : ((Expr.push K π hπ).comp (delta w K σ)).range = (delta w K (π ∘ σ)).range := by
    have hk : (Expr.push K π hπ).comp (delta w K σ) =
      (delta w K (π ∘ σ)).comp (projectAll π hπ K _) := by
      apply LinearMap.ext
      intro f
      exact congrFun (jac_push π hπ σ (fun _ : Unit => rel (tail J w)) f) ()
    rw [hk,LinearMap.range_comp,LinearMap.range_eq_top.mpr (project_onto π hπ _),
      Submodule.map_top]
  have hi := image_balance (delta w K σ) (Expr.push K π hπ) (kill w σ π hπ hr)
  rw [he] at hi
  have hu := (Expr.push K π hπ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hh,finrank_top,Module.finrank_pi,Module.finrank_pi] at hu
  omega

end PadicBetti.Single
