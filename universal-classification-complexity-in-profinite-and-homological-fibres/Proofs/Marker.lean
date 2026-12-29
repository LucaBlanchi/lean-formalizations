module

public import Proofs.Realize

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid

variable {K : Type} [Group K]

def marked (z x : K) : Double K := Coprod.inl x * Coprod.inr z

theorem marked_inj (z : K) : Function.Injective (marked z) := by
  intro x y he
  exact Coprod.inl_injective (mul_right_cancel he)

theorem marked_sep (z : K) (hz : z⁻¹ ≠ z) (x y : K) : (marked z x)⁻¹ ≠ marked z y := by
  intro h
  have he := congrArg (Coprod.lift (1 : K →* K) (MonoidHom.id K)) h
  exact hz (by simpa [marked] using he)

theorem invisible_double (h : Invisible K) : Invisible (Double K) := by
  intro D _ _ φ q
  have e : φ = 1 := by
    apply Coprod.hom_ext <;> apply MonoidHom.ext <;> intro t
    · exact h D (φ.comp Coprod.inl) t
    · exact h D (φ.comp Coprod.inr) t
  rw [e]; rfl

theorem centre_double [Infinite K] :
    Function.Injective (MulAut.conj : Double K →* MulAut (Double K)) := by
  intro x y he
  have hh : MulAut.conj (x⁻¹*y) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
  apply inv_mul_eq_one.mp
  apply double_radical K ⊤ _ (by trivial)
  intro w _
  have hf := DFunLike.congr_fun hh w
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hf
  change _ = w * _ at hf
  rw [← hf,mul_inv_cancel_right]

lemma cyclic {X : Type} [Subsingleton X] (x y : FreeGroup X) : Commute x y := by
  induction x using FreeGroup.induction_on with
  | one => exact Commute.one_left _
  | mul _ _ h h' => exact h.mul_left h'
  | inv_of _ h => exact h.inv_left
  | of i =>
    induction y using FreeGroup.induction_on with
    | one => exact Commute.one_right _
    | of j => rw [Subsingleton.elim i j]
    | mul _ _ h h' => exact h.mul_right h'
    | inv_of _ h => exact h.inv_right

lemma rank_bound {X : Type} (f : FreeGroup X →* K) (hf : Function.Surjective f)
    (hc : Function.Injective (MulAut.conj : K →* MulAut K)) [Nontrivial K] : Nontrivial X := by
  cases subsingleton_or_nontrivial X with
  | inr h => exact h
  | inl h =>
    obtain ⟨x,hx⟩ := exists_ne (1:K)
    exfalso; apply hx; apply hc
    rw [map_one]
    obtain ⟨u,rfl⟩ := hf x
    ext y
    obtain ⟨v,rfl⟩ := hf y
    rw [MulAut.conj_apply,(cyclic u v).map f |>.eq,mul_inv_cancel_right]
    rfl

end ProfiniteFibres
