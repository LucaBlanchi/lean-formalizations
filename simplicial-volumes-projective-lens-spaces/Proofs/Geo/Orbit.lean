module

public import Proofs.Geo.Deck

/-! Scalar actions on the sphere and their two periodic chain operators. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]



variable (h : Order N r)

lemma stepDiff_eq (c : Sc A (Sphere N) m) : stepDiff h c = stepShift h 1 c - c := rfl

lemma deckSum_eq (c : Sc A (Sphere N) m) : deckSum h c = ∑ a, stepShift h a c := by
  rw [deckSum,LinearMap.sum_apply]

@[simp] lemma stepShift_zero (c : Sc A (Sphere N) m) : stepShift h 0 c = c := by
  rw [stepShift,deck_zero,push_id]

lemma stepShift_add (a b : ZMod r) (c : Sc A (Sphere N) m) :
    stepShift h (a+b) c = stepShift h a (stepShift h b c) := by rw [stepShift,deck_add,push_comp];rfl

lemma stepShift_deckSum (a : ZMod r) (c : Sc A (Sphere N) m) :
    stepShift h a (deckSum h c) = deckSum h c := by
  rw [deckSum_eq,map_sum]
  simp only [←stepShift_add]
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (by intro i;rfl)

lemma deckSum_stepShift (a : ZMod r) (c : Sc A (Sphere N) m) :
    deckSum h (stepShift h a c) = deckSum h c := by
  rw [deckSum_eq,deckSum_eq]
  simp only [←stepShift_add]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (by intro i;rfl)

lemma stepDiff_deckSum (c : Sc A (Sphere N) m) : stepDiff h (deckSum h c) = 0 := by
  rw [stepDiff_eq,stepShift_deckSum,sub_self]

lemma deckSum_stepDiff (c : Sc A (Sphere N) m) : deckSum h (stepDiff h c) = 0 := by
  rw [stepDiff_eq,map_sub,deckSum_stepShift,sub_self]

lemma bd_stepShift (a : ZMod r) (c : Sc A (Sphere N) (m+1)) :
    bd (stepShift h a c) = stepShift h a (bd c) := bd_push _ _

lemma bd_deckSum (c : Sc A (Sphere N) (m+1)) : bd (deckSum h c) = deckSum h (bd c) := by
  simp only [deckSum_eq,map_sum,bd_stepShift]

lemma bd_stepDiff (c : Sc A (Sphere N) (m+1)) : bd (stepDiff h c) = stepDiff h (bd c) := by
  simp only [stepDiff_eq,map_sub,bd_stepShift]

lemma deckSum_range (h : Order N r) (c : Sc A (Sphere N) n) :
    deckSum h c = ∑ i ∈ range r, stepShift h (i : ZMod r) c := by
  rw [deckSum_eq]
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr (ZMod.val_lt i))
    (fun _ _ _ _ e => ZMod.val_injective _ e) ?_ ?_
  · intro j hj
    exact ⟨j,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hj)]⟩
  intro i _
  rw [ZMod.natCast_zmod_val]

def stepSweep (h : Order N r) (c : Sc A (Sphere N) n) (s : ℕ) :=
  ∑ i ∈ range s, stepShift h (i : ZMod r) c

def altern (h : Order N r) (s : Bool) : Sc A (Sphere N) n →ₗ[A] Sc A (Sphere N) n :=
  if s then stepDiff h else deckSum h

inductive Tower (h : Order N r) : {n : ℕ} → Bool → Sc A (Sphere N) (n+1) → Prop
  | start {s} {v : Sc A (Sphere N) 1} (e : bd v = seed _) : Tower h s v
  | step {n s} {v : Sc A (Sphere N) (n+2)} {w : Sc A (Sphere N) (n+1)}
      (t : Tower h (!s) w) (e : bd v = altern h s w) : Tower h s v

lemma packet_bd (h : Order N r) {v : Sc A (Sphere N) (n+1)} {c : Sc A (Sphere N) n}
    (e : bd v = diff h.fine c) : bd (packet h v) = stepDiff h c := by
  rw [packet,sweep_bd _ e,stepDiff_eq,stepShift,deck,expand_one]
  rfl

lemma sum_packet (h : Order N r) (v : Sc A (Sphere N) n) :
    deckSum h (packet h v) = total h.fine v := by
  have b (s : ℕ) : ∑ i ∈ range s, stepShift h (i : ZMod r) (packet h v) =
      sweep h.fine v (s * skip r) := by
    induction s with
    | zero => simp [sweep]
    | succ s ih =>
      rw [sum_range_succ,ih,Nat.succ_mul,stepShift,deck,expand_nat]
      change _ + shift _ _ (sweep _ _ _) = _
      unfold sweep;rw [sum_range_add,map_sum]
      simp only [Nat.cast_add,shift_add]
  rw [deckSum_range,b,period_eq,total_range]
  rfl

end CyclicBar.Geo
