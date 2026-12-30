module

public import Proofs.Denominators
public import Proofs.IntegralIntertwiner
public import Proofs.LocalizedFinite

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

variable {d : Torus →* MulAut A} (hd : Scales d)
  {r : MulAut RankFour →* MulAut A} (hr : ∀ u x, r u (j x) = j (u x))
  {P B : Type} [Group P] [Group B] {p : P →* B} {t : P →* Torus}
  {φ : B →* MulAut RankFour}

def act (hd : Scales d) (r : MulAut RankFour →* MulAut A) (p : P →* B) (t : P →* Torus)
    (φ : B →* MulAut RankFour) : P →* MulAut A where
  toFun b := d (t b) * r (φ (p b))
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul,mul_assoc]
    rw [← mul_assoc (d (t y)), (central hd (t y) (r (φ (p x)))).eq, mul_assoc]

lemma act_apply (w : P) (a : A) : act hd r p t φ w a = d (t w) (r (φ (p w)) a) := rfl

include hr in
lemma act_integral (w : P) (x : RankFour) :
    act hd r p t φ w (j x) = d (t w) (j (φ (p w) x)) := by rw [act_apply,hr]

lemma pure {w : P} (he : p w = 1) (a : A) : act hd r p t φ w a = d (t w) a := by
  rw [act_apply,he,map_one,map_one,MulAut.one_apply]

include hr in
lemma unscaled {w : P} (he : t w = 1) (x : RankFour) :
    act hd r p t φ w (j x) = j (φ (p w) x) := by
  rw [act_integral hd hr,he,map_one,MulAut.one_apply]

include h hr in
lemma clears {ψ : B →* MulAut RankFour} {F G : RankFour →* RankFour}
    {k m : ℕ} (hm : m ≠ 0) (hg : ∀ x, F (G x) = x ^ m) {f : A →* A}
    (hf : ∀ x, j (F x) = f (j x) ^ (q ^ k))
    {u v : P} (hu : Unimodular (φ (p u))) (hv : Unimodular (ψ (p v)))
    (he : ∀ a, f (act hd r p t φ u a) = act hd r p t ψ v (f a)) :
    ∀ x, F (φ (p u) x) = ψ (p v) (F x) := by
  apply drop_scalars hm hg hu hv
    (m:=top (t u) * bot (t v)) (n:=top (t v) * bot (t u))
    (mul_ne_zero (top_pos _).ne' (bot_pos _).ne')
  intro x
  apply h.inj
  have h₁ : f (act hd r p t φ u (j x)) ^ (q ^ k) = act hd r p t ψ v (j (F x)) := by
    rw [he,hf,map_pow]
  rw [act_integral hd hr,act_integral hd hr] at h₁
  have hs := congrArg (fun z : A => (z ^ bot (t u)) ^ bot (t v)) h₁
  rw [pow_right_comm (f _),← map_pow,ratio hd,map_pow,pow_right_comm (f _),
    pow_right_comm (d (t v) _),ratio hd] at hs
  rw [map_pow,map_pow,hf,pow_mul,pow_mul _ (top (t v)) _]
  exact hs

end ProfiniteFibres.Dilation
