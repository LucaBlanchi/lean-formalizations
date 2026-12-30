module

public import Proofs.Blocks
public import Proofs.Finite

@[expose] public noncomputable section

namespace ProfiniteFibres

variable {V R W : Type} [CommGroup V] [Group R] [Group W]

lemma recognized {σ : Double R →* MulAut V} (hr : Rigid σ)
    (p q p' q' : W →* Double R) [p.range.FiniteIndex] [q.range.FiniteIndex]
    [p'.range.FiniteIndex] [q'.range.FiniteIndex]
    (T : V × V →* V × V)
    (hT : ∀ w a, T (doubled σ (p w,q w) a) = doubled σ (p' w,q' w) (T a))
    (i j : Bool) (hb : block T i j ≠ 1) :
    ∃ c : Double R, ∀ w, side p' q' j w = MulAut.conj c (side p q i w) := by
  apply hr W _ _ (by cases i <;> simp [side] <;> infer_instance)
    (by cases j <;> simp [side] <;> infer_instance) _ hb
  intro w a
  change proj j (T (units i _)) = σ _ (proj j (T (units i a)))
  rw [units_eq,hT,proj_eq]

lemma block_test [IsMulTorsionFree V] [Nontrivial V] {σ : Double R →* MulAut V} (hr : Rigid σ)
    (p q p' q' : W →* Double R) [p.range.FiniteIndex] [q.range.FiniteIndex]
    [p'.range.FiniteIndex] [q'.range.FiniteIndex]
    (T : V × V →* V × V)
    (hT : ∀ w a, T (doubled σ (p w,q w) a) = doubled σ (p' w,q' w) (T a))
    (hin : Function.Injective T) {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0)
    (h : ∀ a, ∃ b, T b = (a ^ k) ^ m) :
    Input.Matched p q p' q' ∨ Input.Matched q p p' q' := by
  rcases matching hin hk hm h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨c,hc⟩ := recognized hr p q p' q' T hT false false h₁
    obtain ⟨d,hd⟩ := recognized hr p q p' q' T hT true true h₂
    exact .inl ⟨c,d,hc,hd⟩
  · obtain ⟨c,hc⟩ := recognized hr p q p' q' T hT true false h₁
    obtain ⟨d,hd⟩ := recognized hr p q p' q' T hT false true h₂
    exact .inr ⟨c,d,hc,hd⟩

def AbstractComm (G H : Type) [Group G] [Group H] :=
  ∃ (K : Subgroup G) (L : Subgroup H), K.FiniteIndex ∧ L.FiniteIndex ∧ Nonempty (K ≃* L)

lemma iso_comm {G H : Type} [Group G] [Group H] (e : G ≃* H) : AbstractComm G H :=
  ⟨⊤,⊤,inferInstance,inferInstance,⟨(Subgroup.topEquiv.trans e).trans Subgroup.topEquiv.symm⟩⟩

namespace Input

variable {B Q : Type} [Group B] [Group Q] (I : Input B R Q)

abbrev GroupAt (σ : Double R →* MulAut V) (w : R) := I.Extension (doubled σ) w

theorem compare [IsMulTorsionFree V] [Nontrivial V] {σ : Double R →* MulAut V}
    (hr : Rigid σ) (hb : TrivialRadical (Double B))
    (s t : R) (h : AbstractComm (I.GroupAt σ s) (I.GroupAt σ t)) :
    I.π s = I.π t ∨ (I.π s)⁻¹ = I.π t := by
  obtain ⟨K,L,_,_,⟨e⟩⟩ := h
  let f := down K
  let g := (down L).comp e.toMonoidHom
  have hf : f.range.FiniteIndex := down_finite _
  have hg : g.range.FiniteIndex := by
    unfold g
    rw [down_surj _ _ e.surjective]
    infer_instance
  have := finite_image I.left I.left_onto f
  have := finite_image I.left I.left_onto g
  have := finite_image (I.right s) (I.right_onto s) f
  have := finite_image (I.right t) (I.right_onto t) g
  exact I.recognition s t f g (block_test hr _ _ _ _ (induced (preserved hb) e)
    (fun w a => induced_acts (preserved hb) e w a) (induced_injective (preserved hb) e) (scale_ne L) (scale_ne K)
    (induced_hits (preserved hb) e (preserved hb)))

end Input
end ProfiniteFibres
