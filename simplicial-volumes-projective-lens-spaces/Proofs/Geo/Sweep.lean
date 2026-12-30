module

public import Proofs.Geo.Arc

/-! The full rotation of an arc join generates the next sphere homology group. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

lemma total_range (h : Allowed N r) (c : Sc A (Sphere N) n) :
    total h c = ∑ i ∈ range (2*r), shift h (i : ZMod (2*r)) c := by
  rw [total_eq]
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr (ZMod.val_lt i))
    (fun _ _ _ _ e => ZMod.val_injective _ e) ?_ ?_
  · intro j hj
    exact ⟨j,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hj)]⟩
  intro i _
  rw [ZMod.natCast_zmod_val]

def sweep (h : Allowed N r) (c : Sc A (Sphere N) n) (s : ℕ) :=
  ∑ i ∈ range s, shift h (i : ZMod (2*r)) c

lemma sweep_bd (h : Allowed N r) {v : Sc A (Sphere N) (n+1)}
    (e : bd v = diff h c) (s : ℕ) : bd (sweep h v s) = shift h s c - c := by
  induction s with
  | zero => simp [sweep]
  | succ s ih =>
    rw [show sweep h v (s+1) = sweep h v s + shift h s v from sum_range_succ _ _,map_add,
      ih,bd_shift,e,diff_eq,map_sub,←shift_add,Nat.cast_succ]
    abel

lemma half_total (h : Allowed N r) (c : Sc A (Sphere N) n) :
    total h c = sweep h c r + shift h r (sweep h c r) := by
  rw [total_range]
  conv_lhs => arg 1; rw [two_mul]
  rw [sum_range_add,sweep,map_sum]
  simp only [Nat.cast_add,shift_add]

lemma full_stage (h : Allowed N r) (q : 2*j+1 < N)
    (t : Inside (First N j) c) (e : Stage (Live N j) c)
    (inv : ∀ a, shift h a c = c) : Stage (Live N (j+1)) (total h (arc h q c)) := by
  let v := arc h q c
  let a := sweep h v r
  let w := (apex (by omega : 2*j < N)).cone c
  have b : bd a = shift h r w - w := sweep_bd h (arc_bd h q t e.basis.2.1 (inv _)) r
  have s : Stage (Half N j) (bd a) := by
    rw [b,←neg_sub]
    exact (e.half (by omega) t (inv _)).neg
  have p : Inside (chamber (middle j) (imagAt j)) a :=
    Carries.sum fun _ hi => inside_shift _ (fan_north h (mem_range.mp hi)) (arc_fan h q t)
  have f : Inside (chamber (middle j) (-imagAt j)) (-shift h r a) := by
    simpa only [neg_one_smul] using (inside_shift _ (half_flip h) p).smul (-1:A)
  have g : bd a = bd (-shift h r a) := by
    rw [map_neg,bd_shift,b,map_sub,←shift_add,←Nat.cast_add,←two_mul,ZMod.natCast_self,shift_zero,
      neg_sub]
  have z := s.imag q p f g
  rw [sub_neg_eq_add] at z
  rw [half_total]
  exact z

end CyclicBar.Geo
