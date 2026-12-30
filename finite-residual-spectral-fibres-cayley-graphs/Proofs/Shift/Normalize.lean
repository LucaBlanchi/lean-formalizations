module
public import Proofs.Shift.Marker

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

lemma powers (m : ℤ) (v : Plane) :
    act (X^m) v = (v.1+3*m*v.2,v.2) := by
  induction m using Int.inductionOn' _ 0 generalizing v with
  | zero => simp [act_one]
  | succ k _ h =>
    rw [zpow_add,zpow_one,act_mul,h,X,act_of]
    simp [up];ring
  | pred k _ h =>
    rw [zpow_sub,zpow_one,act_mul,h,X,act_inv]
    simp [up];ring

lemma hit_neg (v w : Plane) : hit (-v) w ↔ hit v w := by simp only [hit,same_neg]

lemma normalize (L : Plane ≃+ Plane) (h₁ : L e₁ = e₁) (h₂ : hit (L e₂) e₂)
    (h₃ : hit (L base) base) : ∃ w : P, ∀ v, L v = act w v := by
  have he (v : Plane) : L v = v.1 • e₁ + v.2 • L e₂ := by
    conv => lhs;rw [← expand v,map_add,map_zsmul,map_zsmul,h₁]
  obtain ⟨v,hv⟩ := L.surjective e₂
  rw [he] at hv
  have eq := congrArg Prod.snd hv
  simp [e₁,e₂] at eq
  have hs : (L e₂).2 = 1 ∨ (L e₂).2 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one
    ((mul_comm _ _).trans eq)
  have he₁ : (L e₂).1 % 3 = 0 := by
    obtain ⟨w,hw⟩ := h₂
    have := (congruent w e₂).1
    change (act w e₂).1 % 3 = 0 at this
    rcases hw with e|e
    · rwa [e]
    rw [e,Prod.fst_neg];omega
  have hh : (L e₂).2 = 1 := by
    have hb : L base = e₁ + L e₂ := by rw [he];simp
    obtain ⟨w,hw⟩ := h₃
    have h := congruent w base
    change (act w base).1 % 3 = 1 ∧ (act w base).2 % 3 = 1 at h
    rw [hb] at hw
    rcases hw with e|e <;> have H := congrArg Prod.fst e <;> have T := congrArg Prod.snd e <;>
      simp only [Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at H T <;> omega
  refine ⟨X^((L e₂).1 / 3),fun v => ?_⟩
  rw [powers,he,show 3*((L e₂).1/3) = (L e₂).1 by omega]
  ext <;> simp [e₁,hh,mul_comm]

lemma marker (L : Plane ≃+ Plane) (h₁ : hit (L e₁) e₁) (h₂ : hit (L e₂) e₂)
    (h₃ : hit (L base) base) : ∃ w : P, ∀ v, Same (L v) (act w v) := by
  obtain ⟨x,hx⟩ := h₁
  let A := L.trans (act x⁻¹)
  have hf : Same (A e₁) e₁ := by
    simpa only [act_back] using! hx.map (act x⁻¹)
  have hg : hit (A e₂) e₂ := (hit_act ..).mpr h₂
  have hh : hit (A base) base := (hit_act ..).mpr h₃
  have lift (w : P) (h : ∀ v, Same (A v) (act w v)) :
      ∀ v, Same (L v) (act (x*w) v) := by
    intro v
    have H := (h v).map (act x)
    change Same (act x (act x⁻¹ (L v))) _ at H
    rwa [← act_mul,mul_inv_cancel,act_one,← act_mul] at H
  rcases hf with he|he
  · obtain ⟨w,hw⟩ := normalize A he hg hh
    exact ⟨_,lift w (fun v => Or.inl (hw v))⟩
  obtain ⟨w,hw⟩ := normalize (A.trans (AddEquiv.neg _)) (by simp [he])
    ((hit_neg _ _).mpr hg) ((hit_neg _ _).mpr hh)
  exact ⟨_,lift w (fun v => Or.inr (neg_eq_iff_eq_neg.mp (hw v)))⟩

end FiniteResidual.Shift
