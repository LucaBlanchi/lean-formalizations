module

public import Proofs.ChainMap

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {K : Family} {k m n : ℕ}

def rest (K : Family) (f : Fin m → Fin n) : C K n →ₗ[ℝ] C K m :=
  Chain.bind (fun x => basis (K.res x f))

@[simp] theorem rest_basis (f : Fin m → Fin n) (x : K.obj n) :
    rest K f (basis x) = basis (K.res x f) := bind_basis _ _

theorem rest_comp (g : Fin k → Fin m) (f : Fin m → Fin n) (x : C K n) :
    rest K g (rest K f x) = rest K (f ∘ g) x := by
  have E : (rest K g).comp (rest K f) = rest K (f ∘ g) := by
    apply lin_ext
    intro y
    simp [K.compose]
  exact DFunLike.congr_fun E x

theorem rest_alt_swap (x : C K n) (i j : Fin n) (hne : i ≠ j) :
    rest K (swap i j) (alt K n x) = -alt K n x := by
  have E : (rest K (swap i j)).comp (alt K n) = -alt K n := by
    apply lin_ext
    intro y
    rw [LinearMap.comp_apply, LinearMap.neg_apply, alt_basis,map_smul,map_sum,←smul_neg,
      ←sum_neg_distrib]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight (swap i j)) _ _ ?_
    intro σ
    have h : sgn (swap i j) = -1 := by simp [sgn,Perm.sign_swap hne]
    change _ = -(sgn (σ * swap i j) • basis (K.res y (σ * swap i j)))
    rw [map_smul,rest_basis,K.compose,sgn_mul,h,mul_neg_one,neg_smul,neg_neg]
    rfl
  exact DFunLike.congr_fun E x

/-- Each deletion separately kills the alternation of a cycle. -/
theorem rest_alt_face (x : C K (n+2)) (hx : bd K (n+1) x = 0) (i : Fin (n+2)) :
    rest K i.succAbove (alt K (n+2) x) = 0 := by
  let L : C K (n+2) →ₗ[ℝ] C K (n+1) :=
    Chain.bind (fun y => (mass (n+2))⁻¹ • ∑ j : Fin (n+2), (-1:ℝ)^j.val •
      ∑ τ : Perm (Fin (n+1)), sgn τ • basis (K.res y (j.succAbove ∘ τ)))
  have E : (-1:ℝ)^i.val • (rest K i.succAbove).comp (alt K (n+2)) = L := by
    apply lin_ext
    intro y
    rw [LinearMap.smul_apply,LinearMap.comp_apply,alt_basis,map_smul,map_sum,smul_comm]
    unfold L
    rw [bind_basis,Finset.smul_sum,←sum_slot y i]
    simp only [map_smul,rest_basis,K.compose]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _
  have E' : L = ((mass (n+2))⁻¹ * mass (n+1)) • (alt K (n+1)).comp (bd K (n+1)) := by
    apply lin_ext
    intro y
    unfold L
    rw [bind_basis,LinearMap.smul_apply,LinearMap.comp_apply,bd_basis,map_sum]
    simp only [map_smul,alt_basis,K.compose]
    rw [Finset.smul_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul,smul_smul,smul_smul]
    congr 1
    have := mass_pos (n+1)
    field_simp
  have H := DFunLike.congr_fun (E.trans E') x
  simp only [LinearMap.smul_apply,LinearMap.comp_apply,hx,map_zero,smul_zero] at H
  exact (smul_eq_zero.mp H).resolve_left (by positivity)

/-- Any reindexing that omits an entire vertex factors through the corresponding face. -/
theorem rest_alt_missing (x : C K (n+2)) (hx : bd K (n+1) x = 0)
    (f : Fin m → Fin (n+2)) (i : Fin (n+2)) (hi : ∀ a, f a ≠ i) :
    rest K f (alt K (n+2) x) = 0 := by
  choose g hg using fun a => Fin.exists_succAbove_eq (hi a)
  have he : f = i.succAbove ∘ g := (funext hg).symm
  rw [he,←rest_comp,rest_alt_face _ hx,map_zero]

theorem norm_alt_le (x : C K n) : ‖alt K n x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using Chain.bound (f := alt K n) alt_norm x

end
end ProductVolume.Singular
