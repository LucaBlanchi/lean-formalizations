module

public import Proofs.Classes
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace DenseSpectrum

open FreeGroup Set

variable {α Y : Type} [MulAction (FreeGroup α) Y]

def Matches (S : Set Y) (T : Set α) (b : α → Equiv.Perm S) :=
  ∀ i ∈ T, ∀ x : S, of i • x.val ∈ S → (b i x).val = of i • x.val

theorem patch (w : FreeGroup α) (x : Y) :
    ∃ (U : Set Y) (T : Set α), U.Finite ∧ T.Finite ∧ x ∈ U ∧ w • x ∈ U ∧
      ∀ S : Set Y, U ⊆ S → ∀ b : α → Equiv.Perm S, Matches S T b →
        ∀ hx : x ∈ S, (lift b w ⟨x,hx⟩).val = w • x := by
  induction w using FreeGroup.induction_on generalizing x with
  | one =>
    refine ⟨{x},∅,finite_singleton _,finite_empty,by simp,by simp,?_⟩
    intro S h b _ hx
    simp
  | of i =>
    refine ⟨{x,of i • x},{i},by simp,finite_singleton _,by simp,by simp,?_⟩
    intro S h b hb hx
    rw [lift_apply_of]
    exact hb i (mem_singleton _) _ (h (by simp))
  | inv_of i _ =>
    let y := (of i)⁻¹ • x
    refine ⟨{x,y},{i},by simp,finite_singleton _,by simp,by simp [y],?_⟩
    intro S h b hb hx
    have hy : y ∈ S := h (by simp)
    have he : b i ⟨y,hy⟩ = ⟨x,hx⟩ := by
      apply Subtype.ext
      rw [hb i (mem_singleton _)]
      · simp [y]
      · simpa [y] using hx
    rw [_root_.map_inv,lift_apply_of,← he]
    exact congrArg Subtype.val ((b i).symm_apply_apply _)
  | mul u v hu hv =>
    obtain ⟨U,T,hU,hT,hx,hy,hv⟩ := hv x
    obtain ⟨V,R,hV,hR,_,hz,hu⟩ := hu (v • x)
    refine ⟨U ∪ V,T ∪ R,hU.union hV,hT.union hR,.inl hx,by rw [mul_smul];exact .inr hz,?_⟩
    intro S h b hb hx'
    have h₁ := hv S (subset_union_left.trans h) b (fun i hi => hb i (.inl hi)) hx'
    have h₂ := hu S (subset_union_right.trans h) b (fun i hi => hb i (.inr hi)) (h (.inl hy))
    rw [_root_.map_mul,mul_smul,Equiv.Perm.mul_apply,show lift b v ⟨x,hx'⟩ = _ from
      (Subtype.ext h₁ : lift b v ⟨x,hx'⟩ = (⟨v • x,h (.inl hy)⟩:S))]
    exact h₂

theorem local_perms {S : Set Y} (hS : S.Finite) :
    ∃ b : α → Equiv.Perm S, ∀ T, Matches S T b := by
  classical
  have := hS.to_subtype
  have ex (i : α) : ∃ σ : Equiv.Perm S, ∀ x : S, of i • x.val ∈ S →
      (σ x).val = of i • x.val := by
    let A := {x : S // of i • x.val ∈ S}
    let f : A → S := fun x => x.val
    let g : A → S := fun x => ⟨of i • x.val.val,x.property⟩
    have hg : Function.Injective g := by
      intro x y he
      apply Subtype.ext
      apply Subtype.ext
      apply MulAction.injective (of i)
      exact congrArg Subtype.val he
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g Subtype.val_injective hg
    exact ⟨σ,fun x h => congrArg Subtype.val (hσ ⟨x,h⟩)⟩
  choose b hb using ex
  exact ⟨b,fun _ i _ => hb i⟩

end DenseSpectrum
