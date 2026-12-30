module

public import Proofs.ScaledGenus

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

variable {d : Torus →* MulAut A} (hd : Scales d)
  {r : MulAut RankFour →* MulAut A} (hr : ∀ u x, r u (j x) = j (u x))
  {P Y : Type} [Group P] {p : P →* Base Y} {t : P →* Torus}
  {X K : Type} [Group K] {π : FreeGroup X →* K}
  {ρ : FreeGroup X → Base Y →* MulAut RankFour}

open Monoid

lemma no_trivial (hm : Mounted π ρ) (a : FreeGroup X) (V : Subgroup (Base Y)) [V.FiniteIndex] :
    ∃ b ∈ V, ρ a b ≠ 1 := by
  obtain ⟨R,Q,_,_,I,σ,w,hσ,hw,_,hn⟩ := hm
  by_contra! h
  let W := V.map I.left
  have : W.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective V I.left_onto
  have hs (b : W) : σ b.val = 1 := by
    obtain ⟨_,x,hx,rfl⟩ := b
    have e := h x hx
    rw [hw] at e
    apply MulEquiv.ext; intro z
    exact congrArg Prod.fst (DFunLike.congr_fun e (z,1))
  let p := W.subtype.comp (MonoidHom.fst W W)
  let q := W.subtype.comp (MonoidHom.snd W W)
  have hp : p.range.FiniteIndex := by
    have he : p.range = W := (down_surj _ _ (by intro a; exact ⟨(a,1),rfl⟩)).trans
      (Subgroup.range_subtype W)
    rwa [he]
  have hq : q.range.FiniteIndex := by
    have he : q.range = W := (down_surj _ _ (by intro a; exact ⟨(1,a),rfl⟩)).trans
      (Subgroup.range_subtype W)
    rwa [he]
  have hi : MonoidHom.id Plane ≠ 1 := by
    obtain ⟨z,hz⟩ := exists_ne (1:Plane)
    exact fun e => hz (DFunLike.congr_fun e z)
  obtain ⟨c,hc⟩ := hσ _ p q hp hq (MonoidHom.id _) hi
    (by rintro ⟨x,y⟩ u; change σ x.val u = σ y.val u; rw [hs,hs])
  obtain ⟨v,hv,he⟩ := I.dense (W.comap Coprod.inl) (I.π (w a))
  have hz : (Coprod.inl v : Double R) = 1 := by
    have hh := hc (1,⟨Coprod.inl v,hv⟩)
    simpa [p,q] using hh
  have e := Coprod.inl_injective (hz.trans (map_one _).symm)
  exact hn a a (by rw [← he,e,map_one,inv_one])


include h hr in
lemma nonscalar {φ : Base Y →* MulAut RankFour} {u : P} (hu : Unimodular (φ (p u)))
    (hne : φ (p u) ≠ 1) (hu' : t u = 1) (v : Torus) :
    act hd r p t φ u ≠ d v := by
  intro e
  have he (x : RankFour) : φ (p u) x ^ bot v = x ^ top v := by
    apply h.inj
    rw [map_pow,map_pow,← unscaled hd hr hu',e,ratio hd]
  have h1 : Unimodular 1 := ⟨1,Matrix.det_one,fun _ => Matrix.one_mulVec _⟩
  apply hne
  apply MulEquiv.ext
  exact drop_scalars (F:=MonoidHom.id RankFour) (G:=MonoidHom.id RankFour) (r:=1) one_ne_zero
    (fun x => (pow_one x).symm) hu h1 (bot_pos v).ne' he

end ProfiniteFibres.Dilation
