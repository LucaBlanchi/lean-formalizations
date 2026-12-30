module

public import Proofs.TwistWeight
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Noetherian.Orzech

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable {W : Type} [AddCommGroup W] (z : G) (l : ℕ)

lemma Inter.add {a b : M →+ N} (h : Inter ρ σ a) (k : Inter ρ σ b) : Inter ρ σ (a+b) := by
  intro g; ext x
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.add_apply,map_add]
  exact congrArg₂ (·+·) (DFunLike.congr_fun (h g) x) (DFunLike.congr_fun (k g) x)
lemma Inter.zsmul {a : M →+ N} (h : Inter ρ σ a) (k : ℤ) : Inter ρ σ (k • a) := by
  intro g; ext x
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.smul_apply,map_zsmul]
  exact congrArg (k • ·) (DFunLike.congr_fun (h g) x)
lemma Inter.zero : Inter ρ σ 0 := by intro g; ext; simp

lemma geometric (hc : ∀ a, Commute (σ z) (σ a)) (i : ℕ) :
    ∃ b : N →+ N, Inter σ σ b ∧ ∀ x, b (l • x - op σ z x) =
      (l:ℤ)^i • x - op σ (z^i) x := by
  induction i with
  | zero =>
    refine ⟨0,Inter.zero,?_⟩
    intro x; simp [op]; exact (sub_self x).symm
  | succ i ih =>
    obtain ⟨b,hb,he⟩ := ih
    have hu : Inter σ σ (op σ (z^i)) := by
      intro g; unfold op; rw [map_pow]
      exact ((hc g).pow_left i).eq
    refine ⟨(l:ℤ) • b + op σ (z^i),(hb.zsmul _).add hu,?_⟩
    intro x
    rw [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,he,map_sub,map_nsmul,
      zsmul_sub,← mul_zsmul,pow_succ' (l:ℤ),pow_succ z,op_mul,AddMonoidHom.comp_apply]
    simp only [natCast_zsmul]
    abel

lemma weight_aux [IsNoetherian ℤ W] (f : W →+ (M →+ M))
    (b : M →+ N) (hb : Function.Surjective b)
    (x : ℕ → W) (hx : ∀ i a, b (f (x i) a) = op σ (z⁻¹^i) (b a))
    (hc : ∀ a, Commute (σ z) (σ a)) :
    ∃ c : ℤ, ∃ d : N →+ N, Inter σ σ d ∧ ∀ y, d (l • y - op σ z y) =
      ((l:ℤ)*c) • y - y := by
  let V : ℕ →o Submodule ℤ W :=
    ⟨fun n => Submodule.span ℤ (x '' Set.Iic n),fun _ _ h =>
      Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))⟩
  obtain ⟨k,hk⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ W) V
  have hm : x (k+1) ∈ V k := by
    rw [hk (k+1) (by omega)]
    exact Submodule.subset_span ⟨k+1,show k+1 ≤ k+1 from le_rfl,rfl⟩
  have h (w : W) (hw : w ∈ Submodule.span ℤ (x '' Set.Iic k)) :
      ∃ c : ℤ, ∃ d : N →+ N, Inter σ σ d ∧ ∀ a, d (l • b a - op σ z (b a)) =
        ((l:ℤ)*c) • b a - op σ (z^(k+1)) (b (f w a)) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,hi,rfl⟩ := hw
      change i ≤ k at hi
      obtain ⟨d,hd,he⟩ := geometric z l hc (k-i+1)
      refine ⟨(l:ℤ)^(k-i),d,hd,?_⟩
      intro a
      rw [he,pow_succ' (l:ℤ),hx,← AddMonoidHom.comp_apply (op σ (z^(k+1))) (op σ (z⁻¹^i)),← op_mul,
        inv_pow,← pow_sub _ (by omega)]
      rw [show k+1-i=k-i+1 by omega]
    | zero =>
      refine ⟨0,0,Inter.zero,?_⟩
      intro a; simp
    | add a c _ _ ha hc =>
      obtain ⟨i,d,hd,he⟩ := ha
      obtain ⟨j,e,hj,hf⟩ := hc
      refine ⟨i+j,d+e,hd.add hj,?_⟩
      intro y
      simp only [AddMonoidHom.add_apply,he,hf,map_add,mul_add,add_zsmul]
      abel
    | smul a c _ ha =>
      obtain ⟨i,d,hd,he⟩ := ha
      refine ⟨a*i,a • d,hd.zsmul _,?_⟩
      intro y
      rw [AddMonoidHom.smul_apply,he,map_zsmul,AddMonoidHom.smul_apply,map_zsmul,map_zsmul,
        zsmul_sub,← mul_zsmul,mul_left_comm]
  obtain ⟨c,d,hd,he⟩ := h _ hm
  refine ⟨c,d,hd,?_⟩
  intro y; obtain ⟨a,rfl⟩ := hb y
  rw [he,hx,← AddMonoidHom.comp_apply,← op_mul,inv_pow,mul_inv_cancel,op,map_one]
  rfl

end ProfiniteFibres.Ordinary.Twisted
