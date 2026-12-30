module

public import Proofs.ScaledDescent

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

variable {d : Torus →* MulAut A} (hd : Scales d)
  {r : MulAut RankFour →* MulAut A} (hr : ∀ u x, r u (j x) = j (u x))
  {P B : Type} [Group P] [Group B] {p : P →* B} {t : P →* Torus}
  {φ : B →* MulAut RankFour}

variable {s : Torus →* P} (hs : ∀ z, t (s z) = z) (hp : ∀ z, p (s z) = 1)
  {H : Type} [Group H]

variable {f : RankFour →* H} {g : P →* H}
  {S : Set RankFour} (hS : Subgroup.closure S = ⊤)
  {T : Set t.ker} (hT : Subgroup.closure T = ⊤)

include hS in
lemma power_relation (w : P) (n : ℕ) (h : ∀ x ∈ S, f (x ^ n) = MulAut.conj (g w) (f x)) :
    ∀ x, f (x ^ n) = MulAut.conj (g w) (f x) := by
  have he : f.comp (powMonoidHom n) = (MulAut.conj (g w)).toMonoidHom.comp f :=
    MonoidHom.eq_of_eqOn_dense hS h
  exact fun x => DFunLike.congr_fun he x

lemma split (s : Torus →* P) (hs : ∀ z, t (s z) = z) (w : P) :
    ∃ k : t.ker, w = k.val * s (t w) :=
  ⟨⟨w * (s (t w))⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,hs,mul_inv_cancel]⟩,
    (inv_mul_cancel_right _ _).symm⟩

include h hr hs hp hS hT in
lemma descend_all
    (hk : ∀ x ∈ S, ∀ b ∈ T, f (φ (p b.val) x) = MulAut.conj (g b.val) (f x))
    (h₁ : ∀ x ∈ S, f (x ^ 2) = MulAut.conj (g (s first)) (f x))
    (h₂ : ∀ x ∈ S, f (x ^ odd) = MulAut.conj (g (s second)) (f x)) :
    ∃ F : A →* H, F.comp j = f ∧ ∀ w, Related (act hd r p t φ) F g w := by
  have h₁' := power_relation hS _ _ h₁
  have h₂' := power_relation hS _ _ h₂
  let z := s (first * second)
  have hz (a : A) : act hd r p t φ z a = a ^ q := by
    rw [pure hd (hp _),hs,both hd]
  have hq (x : RankFour) : MulAut.conj (g z) (f x) = f (x ^ q) := by
    unfold z
    rw [mul_comm first second,map_mul,map_mul,map_mul,MulAut.mul_apply,← h₁',← h₂',← pow_mul]
  obtain ⟨F,hF⟩ := lift h f (MulAut.conj (g z)) hq
  have hj : F.comp j = f := MonoidHom.ext (Extends.on_base _ _ hF)
  have he : Extends (F.comp j) (MulAut.conj (g z)) F j := by rw [hj]; exact hF
  have hJ (x : RankFour) : F (j x) = f x := DFunLike.congr_fun hj x
  have hker (w : P) (hw : t w = 1) : Related (act hd r p t φ) F g w := by
    apply descend h hz he
    intro n x
    let u := z ^ n * w * (z ^ n)⁻¹
    have hu : t u = 1 := by simp [u,hw]
    have hv := extends_generators (φ.comp (p.comp t.ker.subtype)) f (g.comp t.ker.subtype)
      hS hT hk ⟨u,hu⟩
    rw [unscaled hd hr hu,hJ,hJ]
    exact DFunLike.congr_fun hv x
  have hc (v : Torus) (n : ℕ) (hv : ∀ a, d v a = a ^ n)
      (hf : ∀ x, f (x ^ n) = MulAut.conj (g (s v)) (f x)) :
      Related (act hd r p t φ) F g (s v) := by
    apply descend h hz he
    intro m x
    have hcomm : Commute (z ^ m) (s v) := ((Commute.all _ _).map s).pow_left _
    rw [hcomm.eq,mul_inv_cancel_right,pure hd (hp _),hs,hv,← map_pow,hJ,hJ,hf]
  have htorus (v : Torus) : Related (act hd r p t φ) F g (s v) := by
    have hv : v ∈ Subgroup.closure ({first,second} : Set Torus) := by rw [generates]; trivial
    apply close_related (α:=(act hd r p t φ).comp s) (f:=F) (g:=g.comp s) _ v hv
    rintro u (rfl|rfl)
    · exact hc _ _ hd.1 h₁'
    · exact hc _ _ hd.2 h₂'
  refine ⟨F,hj,fun w => ?_⟩
  obtain ⟨k,hk⟩ := split s hs w
  exact hk.symm ▸ mul_related (hker k k.property) (htorus (t w))

end ProfiniteFibres.Dilation
