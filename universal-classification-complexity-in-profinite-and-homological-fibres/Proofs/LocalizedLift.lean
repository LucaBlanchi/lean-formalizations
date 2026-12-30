module

public import Proofs.Localized

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

variable {H : Type} [Group H] (f : RankFour →* H) (t : MulAut H)

def Extends (g : A → H) (j : RankFour →* A) :=
  ∀ (a : A) (n : ℕ) (x : RankFour), a ^ (q ^ n) = j x → (t ^ n) (g a) = f x

lemma extend_higher (ht : ∀ x, t (f x) = f (x ^ q))
    {b : H} {n : ℕ} {x : RankFour} (he : (t ^ n) b = f x) {m : ℕ} (hm : n ≤ m) :
    (t ^ m) b = f (x ^ (q ^ (m - n))) := by
  induction m,hm using Nat.le_induction with
  | base => simpa
  | succ m hm ih =>
    rw [pow_succ',MulAut.mul_apply,ih,ht,Nat.succ_sub hm,pow_succ,← pow_mul]

include h in
lemma lift_unique (ht : ∀ x, t (f x) = f (x ^ q)) (a : A) (b : H)
    {n : ℕ} {x : RankFour} (hx : a ^ (q ^ n) = j x) (hb : (t ^ n) b = f x)
    {k : ℕ} {y : RankFour} (hy : a ^ (q ^ k) = j y) : (t ^ k) b = f y := by
  have hn := le_max_left n k
  have hk := le_max_right n k
  have e := h.inj ((higher hx hn).symm.trans (higher hy hk))
  apply (t ^ (max n k - k)).injective
  rw [← MulAut.mul_apply,← pow_add,Nat.sub_add_cancel hk,extend_higher f t ht hb hn,e]
  exact (extend_higher f t ht (n:=0) (b:=f y) (x:=y) rfl
    (Nat.zero_le (max n k - k)) |>.trans (by rw [Nat.sub_zero])).symm

include h in
theorem lift (ht : ∀ x, t (f x) = f (x ^ q)) :
    ∃ g : A →* H, Extends f t g j := by
  choose n x hx using h.clear
  let g (a : A) := (t ^ n a).symm (f (x a))
  have hg : Extends f t g j := fun a _ _ hy =>
    lift_unique h f t ht a (g a) (hx a) (MulEquiv.apply_symm_apply _ _) hy
  refine ⟨{ toFun := g, map_one' := ?_, map_mul' := ?_ },hg⟩
  · exact (hg 1 0 1 (by simp)).trans (map_one _)
  intro a b
  let m := max (n a) (n b)
  obtain ⟨u,hu⟩ : ∃ u, a ^ (q ^ m) = j u := ⟨_,higher (hx a) (le_max_left _ _)⟩
  obtain ⟨v,hv⟩ : ∃ v, b ^ (q ^ m) = j v := ⟨_,higher (hx b) (le_max_right _ _)⟩
  apply (t ^ m).injective
  rw [hg _ m (u*v) (by rw [mul_pow,hu,hv,map_mul]),map_mul,map_mul,hg _ _ u hu,hg _ _ v hv]

lemma Extends.on_base {g : A → H} (hg : Extends f t g j) (x : RankFour) :
    g (j x) = f x := hg _ 0 _ (by simp)

variable [IsMulTorsionFree A]

include h in
lemma power_aut {d : ℕ} (hd : d ∣ q) : ∃ t : MulAut A, ∀ a : A, t a = a ^ d := by
  have he : d ≠ 0 := by intro e; subst d; exact q_ne (zero_dvd_iff.mp hd)
  have hs : Function.Surjective (powMonoidHom d : A →* A) := by
    intro a
    obtain ⟨b,hb⟩ := h.roots a
    obtain ⟨k,hk⟩ := hd
    exact ⟨b ^ k,by rw [powMonoidHom_apply,← pow_mul,mul_comm,← hk]; exact hb⟩
  exact ⟨MulEquiv.ofBijective _ ⟨pow_left_injective he,hs⟩,fun _ => rfl⟩

include h in
omit [IsMulTorsionFree A] in
lemma unique {f g : A →* H} [IsMulTorsionFree H] (he : ∀ x, f (j x) = g (j x)) :
    f = g := by
  ext a
  obtain ⟨n,x,hx⟩ := h.clear a
  apply pow_left_injective (power_ne n)
  dsimp only
  rw [← map_pow,← map_pow,hx,he]

end ProfiniteFibres.Dilation
