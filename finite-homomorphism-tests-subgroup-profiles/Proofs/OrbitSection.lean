module

public import Proofs.Reps

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Classical Finset
variable {Q T G : Type} [Group Q] [Group T] [Group G]

namespace Orbit
variable (U : Subgroup T) (A : Act G) (κ : U →* G)

abbrev Section := {w : T → A // ∀ (u : U) (t : T), w (u.val*t) = w u.val * A.ρ (κ u) (w t)}

abbrev Rest := {i : T ⧸ U // i ≠ idx U 1}

def extend (v : Rest U → A) (i : T ⧸ U) := if h : i ≠ idx U 1 then v ⟨i,h⟩ else 1

@[simp] lemma extend_one (v : Rest U → A) : extend U A v (idx U 1) = 1 := by simp [extend]

def whole (x : A.crossed κ) (v : Rest U → A) (t : T) : A :=
  x.val (res U t) * A.ρ (κ (res U t)) (extend U A v (idx U t))

@[simp] lemma whole_val (x : A.crossed κ) (v : Rest U → A) (u : U) :
    whole U A κ x v u.val = x.val u := by simp [whole]

lemma section_one (w : Section U A κ) : w.val 1 = 1 := by
  have he := w.property 1 1
  simp at he
  exact he

def sectionEquiv : Section U A κ ≃ A.crossed κ × (Rest U → A) where
  toFun w := (⟨fun u => w.val u.val,fun u t => w.property u t.val⟩,fun i => w.val (rep U i.val))
  invFun z := ⟨whole U A κ z.1 z.2,by
    intro u t
    rw [whole_val,whole,whole,res_mul,idx_mul,z.1.2 u _,map_mul κ,A.mul_apply,
      map_mul,mul_assoc]⟩
  left_inv w := by
    apply Subtype.ext
    funext t
    have e : extend U A (fun i => w.val (rep U i.val)) (idx U t) = w.val (rep U (idx U t)) := by
      unfold extend
      split
      · rfl
      · rename_i h
        rw [not_ne_iff.mp h,rep_one,section_one]
    dsimp only [whole]
    rw [e,← w.2,rebuild]
  right_inv z := by
    refine Prod.ext (Subtype.ext (funext fun u => whole_val _ _ _ _ _ u)) ?_
    funext i
    change whole U A κ z.1 z.2 (rep U i.val) = z.2 i
    rw [whole,res_rep,idx_rep,Ext.crossed_one _ _ z.1.2,map_one,one_apply,one_mul,
      extend,dite_eq_left i.property]

lemma section_count [Finite T] :
    Nat.card (Section U A κ) = A.left κ * Nat.card A ^ Nat.card (Rest U) := by
  rw [Nat.card_congr (sectionEquiv _ _ _),Nat.card_prod,Nat.card_fun,left]

end Orbit

end TwoProfiles.Tests.Act
