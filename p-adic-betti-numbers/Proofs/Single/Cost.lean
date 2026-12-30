module

public import Proofs.Single.Marks

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
open Power Covers
variable {J R H K : Type} [Group H] [Field K]
variable {D P Q B A Y : Type} [Group D] [Group P] [Group Q] [Group B]
variable {p : ℕ} (e : FreeGroup Bool →* P) (π : P →* Q) (q : D × P →* H) (b : D →* B)
    (v : H →* B × Q)

variable {T I : Type} (ρ : T → D) (keep : I → Prop)
theorem transition :
    update b (invmark (mark (Q:=Q) ρ keep)) = invmark (mark (b ∘ ρ) keep) := by
  funext a
  change (b ((mark ρ keep a : D × Q)⁻¹).1,_) = _
  rcases a with t|x|⟨i,x⟩ <;> simp [mark,invmark]

theorem marked_onto (h : Function.Surjective (FreeGroup.lift ρ)) :
    Function.Surjective (FreeGroup.lift (invmark (mark (Q:=Q) ρ keep))) := by
  let L := FreeGroup.lift (invmark (mark (Q:=Q) ρ keep))
  have hl (x : Tags T Q I) : mark ρ keep x ∈ L.range := by
    refine ⟨(of x)⁻¹,?_⟩; simp [L, invmark]
  have he (a : FreeGroup T) : (FreeGroup.lift ρ a, (1:Q)) ∈ L.range := by
    induction a using FreeGroup.induction_on with
    | one => rw [map_one]; exact L.range.one_mem
    | of t => rw [FreeGroup.lift_apply_of]; exact hl (.inl t)
    | inv_of t ht => rw [map_inv]; simpa using L.range.inv_mem ht
    | mul x y hx hy => rw [map_mul]; simpa using L.range.mul_mem hx hy
  rintro ⟨d,x⟩
  obtain ⟨a,rfl⟩ := h d
  exact show (_,x) ∈ L.range from by
    have hu : ((1:D),x) ∈ L.range := hl (.inr (.inl x))
    simpa using L.range.mul_mem (he a) hu

variable [Fintype J] [Fintype T] [Fintype I] [Fintype Q] [Fintype Y]
    (F : Y → C T Q I) (θ : GroupOf J (column F).word →* D × P)
    (hf : fitting p e π (invmark (mark ρ keep)) (column F) θ)
    (hv : projects π q b v)
    [Fintype H] (hg : IsPGroup p H)
    (hd : deep π q) (he : ∀ x : P, ∃ a, q (1,e a) = q (1,x))
    (ht : Function.Surjective (FreeGroup.lift (b ∘ ρ)))

omit [Fintype T] [Fintype I] [Fintype Q] in
include hf hv hg hd he ht in
lemma full_images : Function.Surjective (q.comp θ) := by
  apply fills e π q b v _ _ θ hf hv hg hd he
  rw [transition]
  exact marked_onto _ _ ht

include hf hv hg hd he ht in
theorem cost [Fintype B] (hs : Function.Surjective v)
    (K : Type) [Field K] [hnz : NeZero (Fintype.card v.ker : K)] (m n : ℕ)
    (hm : m ∣ Fintype.card H)
    (hn : Module.finrank K (action K (mark (b ∘ ρ) keep) F).range + n =
      Fintype.card (B × Q)) :
    (bettiOne K (q.comp θ).ker : ZMod m) = 1+n := by
  apply @ledger _ _ _ _ _ _ _ _ _ _ _ v hs K _ (by convert hnz using 3) _ (full_images e π q b v ρ keep F θ hf hv hg hd he ht)
    (shadows e π q b v _ _ θ hf hv hg hd he) m n hm
  obtain ⟨hl,hr⟩ := marks e π q b v _ _ θ hf hv
  rw [equal_image _ _ _ hl hr F,transition,show invmark (invmark (mark (Q:=Q) (b ∘ ρ) keep)) =
    mark (b ∘ ρ) keep from funext fun _ => inv_inv _]
  exact hn

end PadicBetti.Single
