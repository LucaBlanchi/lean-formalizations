module

public import Proofs.Central

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

open G

def Full (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (a : K) :=
  ∀ c : ZMod p, a ≠ algebraMap (ZMod p) K c

lemma Full.ne_zero (h : Full p a) : a ≠ 0 := by simpa using h 0

def powerMap (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (a : K) :
    K →ₗ[ZMod p] K where
  toFun x := x + (p.choose 2 : ZMod p) • (a*x)
  map_add' x y := by rw [mul_add,smul_add]; abel
  map_smul' c x := by rw [mul_smul_comm,smul_comm (p.choose 2 : ZMod p) c,smul_add]; rfl

lemma powerMap_inj (h : Full p a) : Function.Injective (powerMap p a) := by
  let c := (p.choose 2 : ZMod p)
  have he (x : K) : powerMap p a x = (1 + algebraMap (ZMod p) K c * a) * x := by
    change x + c • (a*x) = _
    rw [add_mul,one_mul,mul_assoc,Algebra.smul_def]
  have hn : 1 + algebraMap (ZMod p) K c * a ≠ 0 := by
    intro hz
    by_cases hc : c = 0
    · simp [hc] at hz
    apply h (-c⁻¹)
    have hne : algebraMap (ZMod p) K c ≠ 0 := map_ne_zero_iff _ (algebraMap (ZMod p) K).injective
      |>.mpr hc
    erw [map_neg,map_inv₀]
    apply mul_left_cancel₀ hne
    rw [mul_neg,mul_inv_cancel₀ hne]
    exact eq_neg_of_add_eq_zero_right hz
  intro x y heq
  rw [he,he] at heq
  exact mul_left_cancel₀ hn heq

lemma pivot_pow (C : Frame p K) (a : K) (x : C.V) :
    pivot C a x ^ p = z C a (powerMap p a (C.top x)) := by
  rw [p_pow,t_pivot,one_smul]; rfl

structure Transport (C : Frame p K) (a b : K) (W V : Submodule (ZMod p) K) where
  S : K ≃ₗ[ZMod p] K
  mem : ∀ x, x ∈ W ↔ S x ∈ V
  intertwine : ∀ x ∈ W, S (a*x) = b*S x
  t : C.V ≃+ C.V
  top : ∀ x, C.top (t x) = S (C.top x)
  soc : ∀ x, t (C.soc x) = C.soc (S x)
  T : C.V ≃ C.V
  delta : ∀ x y, C.top x - C.top y ∈ W → T x - T y = t (x-y)
  pow : ∀ x, powerMap p b (C.top (T x)) = S (powerMap p a (C.top x))

variable {W V : Submodule (ZMod p) K}

lemma transport [Finite K] (C : Frame p K) (ha : Full p a) (hb : Full p b)
    (h : Partial a b W V) : Nonempty (Transport C a b W V) := by
  obtain ⟨S,hm,hi⟩ := h
  obtain ⟨t,ht,hs⟩ := C.lift_equiv S
  let e (x : K) (hx : Full p x) : K ≃ₗ[ZMod p] K :=
    LinearEquiv.ofBijective (powerMap p x)
      ⟨powerMap_inj hx,Finite.injective_iff_surjective.mp (powerMap_inj hx)⟩
  let L := (e a ha).trans (S.trans (e b hb).symm)
  have hl (x) : powerMap p b (L x) = S (powerMap p a x) :=
    (e b hb).apply_symm_apply _
  have hw (x) (hx : x ∈ W) : L x = S x := by
    apply powerMap_inj hb
    rw [hl]
    change S (x + (p.choose 2 : ZMod p) • (a*x)) = S x + (p.choose 2 : ZMod p) • (b*S x)
    rw [map_add,map_smul,hi x hx]
  obtain ⟨s,hsec⟩ := Function.surjective_iff_hasRightInverse.mp C.onto
  let T (x : C.V) := t x + s (L (C.top x)-S (C.top x))
  have top (x) : C.top (T x) = L (C.top x) := by
    unfold T
    rw [map_add,ht,hsec _]
    abel
  have delta (x y) (hxy : C.top x - C.top y ∈ W) : T x - T y = t (x-y) := by
    have hh := hw _ hxy
    rw [map_sub,map_sub] at hh
    have hh' : L (C.top x)-S (C.top x) = L (C.top y)-S (C.top y) := by
      have hh' := congrArg (· + (L (C.top y)-S (C.top x))) hh
      abel_nf at hh' ⊢
      exact hh'
    unfold T
    rw [hh',map_sub]
    abel
  have inj : Function.Injective T := by
    intro x y he
    have ht' : C.top x = C.top y := L.injective (by rw [← top,← top,he])
    unfold T at he
    rw [ht'] at he
    exact t.injective (add_right_cancel he)
  exact ⟨⟨S,hm,hi,t,ht,hs,Equiv.ofBijective T ⟨inj,Finite.injective_iff_surjective.mp inj⟩,
    delta,fun x => (congrArg (powerMap p b) (top x)).trans (hl _)⟩⟩

end TwoProfiles.Siblings
