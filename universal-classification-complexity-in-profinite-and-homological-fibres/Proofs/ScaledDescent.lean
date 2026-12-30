module

public import Proofs.ScaledAction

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

def Related (α : P →* MulAut A) (f : A →* H) (g : P →* H) (w : P) :=
  ∀ a, f (α w a) = MulAut.conj (g w) (f a)

variable {α : P →* MulAut A} {f : A →* H} {g : P →* H}

lemma close_related {S : Set P} (hv : ∀ w ∈ S, Related α f g w)
    (w : P) (hw : w ∈ Subgroup.closure S) : Related α f g w := by
  induction hw using Subgroup.closure_induction with
  | mem x hx => exact hv _ hx
  | one => intro a; simp
  | mul x y _ _ hx hy =>
    intro a; rw [map_mul,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,hx,hy]
  | inv x _ hx =>
    intro a
    have e := hx (α x⁻¹ a)
    rw [map_inv,MulAut.apply_inv_self] at e
    rw [map_inv,map_inv,map_inv,e,MulAut.inv_apply_self]

lemma mul_related {u v : P} (hu : Related α f g u) (hv : Related α f g v) :
    Related α f g (u*v) := by
  intro a; rw [map_mul,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,hu,hv]

include h in
lemma descend {z w : P} (hz : ∀ a, α z a = a ^ q)
    (hf : Extends (f.comp j) (MulAut.conj (g z)) f j)
    (hw : ∀ (n : ℕ) (x : RankFour),
      f (α (z ^ n * w * (z ^ n)⁻¹) (j x)) =
        MulAut.conj (g (z ^ n * w * (z ^ n)⁻¹)) (f (j x))) :
    Related α f g w := by
  intro a
  obtain ⟨n,x,hx⟩ := h.clear a
  have he (a : A) : (MulAut.conj (g z) ^ n) (f a) = f (α (z ^ n) a) := by
    obtain ⟨k,y,hy⟩ := h.clear a
    apply (MulAut.conj (g z) ^ k).injective
    rw [← MulAut.mul_apply,← pow_add,Nat.add_comm k n, pow_add,MulAut.mul_apply,hf _ k y hy]
    rw [map_pow,pow_apply hz]
    have h' : (a ^ (q ^ n)) ^ (q ^ k) = j (y ^ (q ^ n)) := by rw [pow_right_comm,hy,map_pow]
    rw [hf _ k _ h']
    have hq (y : RankFour) : MulAut.conj (g z) ((f.comp j) y) = (f.comp j) (y ^ q) := by
      have hh := hf (j y) 1 (y ^ q) (by rw [pow_one,map_pow])
      rw [pow_one] at hh
      exact hh
    simpa only [Nat.sub_zero] using extend_higher _ _ hq (b:=(f.comp j) y) (x:=y)
      (n:=0) rfl (Nat.zero_le n)
  apply (MulAut.conj (g z) ^ n).injective
  rw [he]
  have hw' := hw n x
  have hex : α (z ^ n) a = j x := by rw [map_pow,pow_apply hz,hx]
  rw [← hex,← he] at hw'
  simp only [map_mul,map_inv,map_pow,MulAut.mul_apply,MulAut.inv_apply_self] at hw'
  rw [map_pow]
  exact hw'

end ProfiniteFibres.Dilation
