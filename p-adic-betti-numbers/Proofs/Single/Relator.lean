module

public import Proofs.Single.Handles

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
open Power Covers
variable {J R H K : Type} [Group H] [Field K]
open Double
open Finset
variable [Fintype J]

def tail (J : Type) [Fintype J] (w : FreeGroup R) : FreeGroup (Core J R) :=
  handles (fun j b => of (.inr (.inl (j,b)))) univ.toList *
    FreeGroup.map (fun x => .inr (.inr x)) w

abbrev Letters (J R : Type) := Alphabet (Core J R)
abbrev GroupOf (J : Type) [Fintype J] (w : FreeGroup R) := Source (tail J w)

variable (w : FreeGroup R)

lemma halves (t : FreeGroup (Frame J R) →* H) :
    t (edge (tail J w)) =
      Power.comm (t (of (pin true))) (t (of (pin false))) *
        (handles (fun j b => t (of (handle j b))) univ.toList *
          FreeGroup.lift (fun r => t (of (port r))) w) := by
  have he : (t.comp (FreeGroup.map Sum.inr)).comp
      (FreeGroup.map (fun x : R => .inr (.inr x))) =
      FreeGroup.lift (fun r => t (of (port r))) := by ext a : 1; simp [port]
  simp only [Double.edge,tail,Power.comm,map_mul,map_inv,map_handles,FreeGroup.map.of]
  rw [← he]
  rfl

lemma both (t : FreeGroup (Letters J R) →* H) :
    t (rel (tail J w)) =
    (t.comp (copy true)) (edge (tail J w)) * ((t.comp (copy false)) (edge (tail J w)))⁻¹ := by
  rw [Double.rel,map_mul,map_inv]; rfl

def delta (K : Type) [Field K] (σ : Letters J R → H) :=
  (LinearMap.proj ()).comp (jac K σ (fun _ : Unit => rel (tail J w)))

lemma delta_apply (σ : Letters J R → H) (f : Letters J R → H → K) :
    delta w K σ f = (evaluate σ f (rel (tail J w))).fibre := rfl

def patch (x y : H → K) (d : J → Bool → H → K) : Letters J R → H → K
  | .inl (.inl (_,b)) => if b then x else y
  | .inl (.inr (.inr (.inl (j,b)))) => d j b
  | _ => 0

def valued (σ : Letters J R → H) (f : Letters J R → H → K) (b : Bool) :=
  (evaluate σ f).comp (copy b)

omit [Fintype J] in
lemma valued_left (σ : Letters J R → H) (f : Letters J R → H → K) (a : Frame J R) :
    valued σ f true (of a) = ⟨σ (.inl a),f (.inl a)⟩ := by
  simp [valued,copy,evaluate_of]

omit [Fintype J] in
lemma valued_right (σ : Letters J R → H) (f : Letters J R → H → K) (a : Frame J R) :
    valued σ f false (of a) = ⟨σ (.inr a),f (.inr a)⟩ := by
  simp [valued,copy,evaluate_of]

lemma local_delta (σ : Letters J R → H) (x y : H → K) (d : J → Bool → H → K) :
    delta w K σ (patch x y d) =
      let c := Power.comm (⟨σ (.inl (pin true)),x⟩ : Lift K H) ⟨σ (.inl (pin false)),y⟩
      c.fibre + translate c.base
        (series (fun j b => σ (.inl (handle j b))) d univ.toList).fibre := by
  have hr : valued σ (patch x y d) false = evaluate (fun a => σ (.inr a)) 0 := by
    ext a : 1; rw [valued_right,evaluate_of]; rfl
  have hl : FreeGroup.lift (fun r => valued σ (patch x y d) true (of (port r))) =
      evaluate (fun r => σ (.inl (port r))) 0 := by
    ext a : 1; rw [FreeGroup.lift_apply_of,valued_left,evaluate_of]; rfl
  rw [delta_apply,both]
  change (valued σ (patch x y d) true (edge _) * (valued σ (patch x y d) false (edge _))⁻¹).fibre = _
  rw [hr,halves,hl]
  simp only [valued_left]
  ext a
  simp only [Lift.fibre_mul,Lift.fibre_inv,fibre_zero,Pi.zero_apply,neg_zero,add_zero]
  rfl

end PadicBetti.Single
