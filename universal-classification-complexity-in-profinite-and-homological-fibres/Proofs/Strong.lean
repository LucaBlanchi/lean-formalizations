module

public import Proofs.TowerFamily
public import Proofs.ScalarHomology
public import Proofs.CubeModel

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter SemidirectProduct CategoryTheory ProfiniteFibres.Dilation Bounded Monoid FreeBase
def ProjectedFamilies (E : ℕ → ℕ → Prop) :=
  ∃ (A : Type) (_ : CommGroup A) (_ : IsMulTorsionFree A) (j : RankFour →* A), Localized j ∧
    ∀ (K : Type) [Group K] [Group.IsFinitelyPresented K] [Group.ResiduallyFinite K],
      NoTorsion K → ∀ δ : Torus →* MulAut K,
      ∃ (B : Type) (_ : Group B) (q : B →* Delta δ) (α : ℕ → B →* MulAut A),
        Groups E q α ∧ Towers q α ∧
        (∀ i, Ordinary.Chains.CyclicTorsion (q.comp (SemidirectProduct.rightHom (φ:=α i)))) ∧
        ∃ w, q w = SemidirectProduct.inr first ∧ (∀ i a, α i w a = a^2) ∧
          ((∀ k, δ first k = k) → (∀ b, Commute w b) ∧
            (∀ b : B ≃* B, (∀ x, q (b x) = q x) → b w = w) ∧ ∀ i, Ordinary.Projected (α i) w)


lemma trivial_action {Y K : Type} [Group K] (δ : Torus →* MulAut K)
    (hδ : ∀ k, δ first k = k) : ∀ b : Total Y δ, Commute (SemidirectProduct.inr first) b := by
  intro b
  have he (x : BaseK Y K) : on_K Y δ first x = x := by
    induction x using Coprod.induction_on with
    | inl a => exact on_left _ _ _
    | inr b => rw [on_right,hδ]
    | mul x y hx hy => rw [map_mul,hx,hy]
  apply SemidirectProduct.ext <;> simp [he,mul_comm first]

lemma fix_first {Y K : Type} [Group K] [Nonempty Y] (δ : Torus →* MulAut K)
    (w : Total Y δ) (hw : ∀ x, Commute w x) (b : Total Y δ ≃* Total Y δ)
    (hb : ∀ x, retract Y δ (b x) = retract Y δ x) : b w = w := by
  have hc (x : Total Y δ) : Commute (b w * w⁻¹) x := by
    obtain ⟨y,rfl⟩ := b.surjective x
    exact ((hw y).map b).mul_left (hw _).inv_left
  have he : weight Y δ (b w) = weight Y δ w := congrArg (fun x : Delta δ => x.right) (hb w)
  let a : (weight Y δ).ker := ⟨b w * w⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]⟩
  have ha := kernel_radical δ ⊤ a (Subgroup.mem_top _) (fun x _ => Subtype.ext (hc _).eq)
  exact mul_inv_eq_one.mp (congrArg Subtype.val ha)

open Machine

set_option maxHeartbeats 600000 in
theorem strong {E : ℕ → ℕ → Prop} (hw : WordModel E) : ProjectedFamilies E := by
  obtain ⟨Y,_,_,X,H,_,π,ρ,v,hr,hm,he,hf⟩ := Surface.simultaneous hw
  obtain ⟨A,_,_,j,h⟩ := exists_localized
  obtain ⟨d,hd⟩ := scales h
  obtain ⟨r,hr'⟩ := extend_aut h
  refine ⟨A,inferInstance,inferInstance,j,h,?_⟩
  intro K _ _ _ hk δ
  obtain ⟨k,V,hV,ht⟩ := base_tower δ Y
  obtain ⟨U,hU,hu⟩ := fibre_tower h
  have : Group.IsFinitelyPresented (P Y δ) := total_fp δ
  have := generated (P Y δ)
  let α (i) := model hd r δ ρ (v i)
  let q := retract (Big Y) δ
  have hg : Groups E q α := groups h hd hr' δ hk (big_mounted hm) (big_recipe hr) v
    (fun b => hf.2.1 (diagonal (remember Y) b)) he
  refine ⟨P Y δ,inferInstance,q,α,hg,⟨U,V,hu,hU,hV,fun i => slice_farber (α i) hu hU hV,?_⟩,?_,?_⟩
  · intro i l
    obtain ⟨_,u,c,hc,hq,hV'⟩ := joint δ h hd (r:=r) ht hm (v i) (v l)
    exact matched_joint hu hU hV (hg.2.1 i).2.2.2.2.1 (hg.2.1 l).2.2.2.2.1 hc hq hV'
  · intro i
    obtain ⟨w,hw⟩ := (hg.2.1 i).2.2.2.2.1
    exact Ordinary.Chains.cyclic_torsion h q rightHom
      (Ordinary.Chains.similar_of_blocks hd h hr' (Dilation.proj (Big Y) δ) (weight (Big Y) δ)
        (blocks_of_recipe (big_recipe hr) v) i) w hw
  let w : P Y δ := SemidirectProduct.inr first
  have ha (i : ℕ) (a : A) : α i w a = a^2 := by
    unfold α model w
    rw [pure hd (proj_zero δ _ _)]; exact hd.1 _
  refine ⟨w,?_,ha,?_⟩
  · apply SemidirectProduct.ext <;> simp [q,w,retract]
  intro hδ
  exact ⟨trivial_action _ hδ,fix_first δ w (trivial_action _ hδ),fun i => Ordinary.scalar_comparison h (trivial_action _ hδ) (ha i)⟩

end ProfiniteFibres.Tower
