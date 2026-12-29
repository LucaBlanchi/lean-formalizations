module

public import Proofs.Collision

@[expose] public noncomputable section

namespace PadicBetti.Power.Pattern

open FreeGroup Filter

variable {I A : Type} [DecidableEq A] (P : Pattern I A)

lemma advances (i : Sign I) {y : ℕ → FreeGroup A} (k : ℕ)
    (hy : ∀ᶠ n in atTop, ¬ copies (P.block (flip i)) k <+: (y n).toWord) :
    P.Hit i (fun n => (P.elem i)^n * y n) := by
  intro m
  filter_upwards [hy,eventually_ge_atTop (m+k)] with n hn h
  have he : (P.elem i ^ n).toWord = copies (P.block i) (n-k) ++ copies (P.block i) k := by
    rw [← copies_add,Nat.sub_add_cancel (by omega),elem,← copies_mk,toWord_mk,copies,
      ((P.cyclic i).flatten_replicate n).1.reduce_eq]
  rcases dilemma (y n) he with h'|h'
  · apply List.IsPrefix.trans _ h'
    obtain ⟨k',e⟩ := Nat.exists_eq_add_of_le (show m ≤ n-k from by omega)
    rw [e,copies_add]; exact List.prefix_append _ _
  · rw [copies_inv,← P.dual] at h'; contradiction

lemma starts (i : Sign I) (x : FreeGroup A) :
    P.Hit i (fun n => (P.elem i)^n * x) := by
  apply P.advances _ (x.toWord.length+1)
  exact Eventually.of_forall (fun n h => Nat.not_succ_le_self _ ((P.long _ _).trans h.length_le))

lemma transitions {i j : Sign I} {x : FreeGroup A} {y : ℕ → FreeGroup A}
    (hy : P.Hit j y)
    (hs : flip i = j → ∀ t : ℤ, P.elem j ^ t ≠ x) :
    P.Hit i (fun n => (P.elem i)^n * (x * y n)) := by
  apply P.advances _ (x.toWord.length+(copies (P.block j) x.toWord.length ++ P.lead j).length+2)
  filter_upwards [hy (x.toWord.length+1)] with n hn
  intro he
  obtain ⟨h,t,h'⟩ := P.collision (x:=x) hn he
  rw [h] at h'
  exact hs h t h'

lemma pair {i : I} {x : FreeGroup A} {y : ℕ → FreeGroup A}
    (hy : P.Hit (i,false) y)
    (hs : ∀ t : ℤ, P.W i ^ t ≠ x) :
    P.Hit (i,true) (fun n => P.W i ^ n * (x * y n)) := by
  apply P.transitions hy
  intro _ t
  change P.elem (flip (i,true)) ^ t ≠ x
  rw [P.inverse,inv_zpow,← zpow_neg]
  exact hs _

lemma pair' {i j : I} {x : FreeGroup A} {y : ℕ → FreeGroup A}
    (hy : P.Hit (j,true) y)
    (hs : i = j → ∀ t : ℤ, P.W i ^ t ≠ x) :
    P.Hit (i,false) (fun n => (P.W i ^ n)⁻¹ * (x * y n)) := by
  have e : ∀ n : ℕ, (P.W i ^ n)⁻¹ = P.elem (i,false)^n := fun n => by
    rw [← inv_pow,W,← P.inverse]; rfl
  simp only [e]
  apply P.transitions hy
  intro h; have he : i=j := congrArg Prod.fst h
  subst j; exact hs rfl

end PadicBetti.Power.Pattern
