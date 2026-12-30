module

public import Proofs.Enlarge

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter Monoid FreeBase SemidirectProduct ProfiniteFibres.Dilation

variable {Y K : Type} [Group K]

def substJ (Y K : Type) [Group K] (n : ℕ) : J Y K →* J Y K :=
  (arrange Y K).symm.toMonoidHom.comp ((late (mover Y K) n).comp (arrange Y K).toMonoidHom)

lemma rearrange (n : ℕ) (g : J Y K) :
    arrange Y K (substJ Y K n g) = late (mover Y K) n (arrange Y K g) :=
  MulEquiv.apply_symm_apply _ _

lemma subst_separates [Nonempty Y] : separates (substJ Y K) := by
  intro g hg
  have hh : arrange Y K g ≠ 1 :=
    fun e => hg ((arrange Y K).injective (e.trans (map_one _).symm))
  filter_upwards [late_separates _ mover_inj _ hh] with n hn he
  apply hn
  rw [← rearrange,he,map_one]

lemma subst_a (n : ℕ) (y : Y) :
    substJ Y K n (vertex Y K (aLetter y)) = vertex Y K (aLetter y) := by
  apply (arrange Y K).injective
  rw [rearrange,arrange_a]; rfl

lemma subst_b (n : ℕ) (y : Y) :
    substJ Y K n (vertex Y K (bLetter y)) =
    vertex Y K ((anchor Y ^ n) * aLetter y * (anchor Y ^ n)⁻¹) := by
  apply (arrange Y K).injective
  rw [rearrange,arrange_b,late,SemidirectProduct.map_inl,FreeGroup.map.of,move,one_mul]
  simp only [map_mul,map_inv,map_pow,arrange_anchor,arrange_a]
  rw [← map_pow,← map_inv,← SemidirectProduct.inl_aut,shift_apply,mul_one]

lemma subst_anchor (n : ℕ) :
    substJ Y K n (vertex Y K (anchor Y)) = vertex Y K (anchor Y) := by
  apply (arrange Y K).injective
  rw [rearrange,arrange_anchor]; rfl

lemma subst_left (n : ℕ) (a : FreeGroup (Big Y)) :
    ∃ b, substJ Y K n (vertex Y K a) = vertex Y K b := by
  induction a using FreeGroup.induction_on with
  | one => exact ⟨1,by simp⟩
  | inv_of x h => obtain ⟨b,hb⟩ := h; exact ⟨b⁻¹,by rw [map_inv,map_inv,hb,map_inv]⟩
  | mul _ _ h h' =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := h'
    exact ⟨a*b,by rw [map_mul,map_mul,ha,hb,map_mul]⟩
  | of x =>
    rcases x with ((y|y)|⟨⟩)
    · exact ⟨_,subst_a n y⟩
    · exact ⟨_,subst_b n y⟩
    · exact ⟨_,subst_anchor n⟩

lemma subst_right (n : ℕ) (x : FreeGroup (Big Y)) :
    substJ Y K n (Coprod.inl (Coprod.inr x)) = Coprod.inl (Coprod.inr x) := by
  apply (arrange Y K).injective
  rw [rearrange,arrange_right]; rfl

lemma subst_k (n : ℕ) (x : K) :
    substJ Y K n (Coprod.inr x) = Coprod.inr x := by
  apply (arrange Y K).injective
  rw [rearrange,arrange_k]; rfl

end ProfiniteFibres.Tower
