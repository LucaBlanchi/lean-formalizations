module

public import Proofs.PlaneRep
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public noncomputable section

namespace ProfiniteFibres.Affine
open Classical

open Matrix Machine

abbrev Four := Fin 2 ⊕ Fin 2
abbrev Seven := (Four ⊕ Unit) ⊕ Fin 2

def vector (x : RankFour) : Four → ℤ := Sum.elim x.1.toAdd x.2.toAdd
def column (x : RankFour) : Matrix Four Unit ℤ := Matrix.of fun i _ => vector x i

lemma vector_surj : Function.Surjective vector := by
  intro v
  exact ⟨(.ofAdd (v ∘ Sum.inl),.ofAdd (v ∘ Sum.inr)),by funext i; cases i <;> rfl⟩

lemma column_inj : Function.Injective column := by
  intro x y he
  apply Prod.ext <;> apply Multiplicative.toAdd.injective <;> funext i
  · exact congrArg (fun m => m (.inl i) ()) he
  · exact congrArg (fun m => m (.inr i) ()) he

lemma column_mul (x y : RankFour) : column (x*y) = column y + column x := by
  rw [add_comm]
  ext i j
  cases i <;> rfl

lemma column_one : column 1 = 0 := by
  ext i j; cases i <;> rfl

variable {B : Type} [Group B] {ρ : ℕ → B →* MulAut RankFour}

lemma four_rep (h : Blocks ρ) (k : ℕ) :
    ∃ M : B →* Matrix Four Four ℤ, (∀ b, (M b).det = 1) ∧
      ∀ b x, M b * column x = column (ρ k b x) := by
  choose A C ha hc hh using h k
  let f (b : B) : Matrix Four Four ℤ := fromBlocks (rep (A b)) 0 0 (rep (C b))
  have he (b : B) (x : RankFour) : f b *ᵥ vector x = vector (ρ k b x) := by
    unfold f
    rw [fromBlocks_mulVec,hh]
    simp only [zero_mulVec,add_zero,zero_add]
    change Sum.elim (rep (A b) *ᵥ x.1.toAdd) (rep (C b) *ᵥ x.2.toAdd) = _
    rw [rep_action,rep_action]
    rfl
  let M : B →* Matrix Four Four ℤ := {
    toFun := f
    map_one' := by
      apply ext_iff_mulVec.mpr
      intro v; obtain ⟨x,rfl⟩ := vector_surj v
      rw [he,map_one,MulAut.one_apply,one_mulVec]
    map_mul' := by
      intro a b
      apply ext_iff_mulVec.mpr
      intro v; obtain ⟨x,rfl⟩ := vector_surj v
      rw [he,map_mul,MulAut.mul_apply,← mulVec_mulVec,he,he] }
  refine ⟨M,?_,?_⟩
  · intro b
    change (f b).det = 1
    unfold f
    rw [det_fromBlocks_zero₂₁,rep_det _ (ha _),rep_det _ (hc _),one_mul]
  · intro b x
    ext i j
    exact congrFun (he b x) i

end ProfiniteFibres.Affine
