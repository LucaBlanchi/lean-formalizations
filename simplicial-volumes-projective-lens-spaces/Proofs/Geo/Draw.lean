module

public import Proofs.Geo.Diagram

/-! Drawing the homogeneous bar simplex on the sphere compatibly with faces and translations. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

lemma height_shift (a : ZMod (2*r)) (v : Fin n → ZMod (2*r)) (x : Body n) (k : ℕ) :
    height (fun i => a + v i) x k = phase a * height v x k := by
  rw [height,height,mul_sum]
  apply sum_congr rfl
  intro s _
  simp only [shade]
  split_ifs <;> simp [phase_add,mul_left_comm]

lemma diagram_shift (a : ZMod (2*r)) (v : Fin n → ZMod (2*r)) (x : Body n) :
    diagram (fun i => a + v i) x = phase a • diagram v x := by
  funext i
  simp [diagram,height_shift,mul_add,mul_assoc]

lemma unit_shift (a : ZMod (2*r)) (x : Pt) :
    unit N (phase a • x) = phase a • unit N x := by
  have e : square N (phase a • x) = square N x := by simp [square]
  rw [unit,unit,e,smul_comm]

def draw (h : Allowed N r) (hn : n ≤ N) (v : Fin n → ZMod (2*r)) : Sing (Sphere N) n where
  toFun x := ⟨_,unit_mem (diagram_fits h hn v x) (diagram_ne v x)⟩
  continuous_toFun := by
    have d : Continuous (diagram v) := by
      exact continuous_pi fun i => (height_cont v _).add ((height_cont v _).mul continuous_const)
    rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
    exact (unit_cont N).comp_continuous d (fun x => ⟨diagram_fits h hn v x,diagram_ne v x⟩)

lemma draw_map (h : Allowed N r) (hn : n ≤ N) (hm : m ≤ N)
    (v : Fin n → ZMod (2*r)) (f : Fin m ↪o Fin n) :
    (draw h hn v).comp (reindex f) = draw h hm (v ∘ f) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change unit N (diagram v (reindex f x)) = unit N (diagram (v ∘ f) x)
  apply congrArg
  funext i
  simp only [diagram,height_map]

lemma draw_shift (h : Allowed N r) (hn : n ≤ N)
    (v : Fin n → ZMod (2*r)) (a : ZMod (2*r)) :
    draw h hn (fun i => a + v i) = post (turn h a) (draw h hn v) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change unit N (diagram (fun i => a + v i) x) = phase a • unit N (diagram v x)
  rw [diagram_shift,unit_shift]

lemma gap_one (x : Body 1) : gap {0} x = 1 := by
  have l : lo {0} x = 1 := le_antisymm ((lo_iff _ _).mp le_rfl).1
    ((lo_iff _ _).mpr ⟨le_rfl,by simp⟩)
  have g : hi {0} x = 0 := le_antisymm ((hi_iff _ _).mpr
    ⟨le_rfl,by intro i h;exact (h (mem_singleton.mpr (Subsingleton.elim _ _))).elim⟩) (hi_nn _ _)
  simp [gap,l,g]

omit [NeZero r] in
lemma diagram_one (v : Fin 1 → ZMod (2*r)) (x : Body 1) :
    diagram v x = Pi.single 0 (phase (v 0)) := by
  funext i
  rw [diagram,height_zero _ _ (by omega : 1 < 2*i+2),zero_mul,add_zero]
  by_cases e : i = 0
  · subst i
    have y := height_value v x (singleton_nonempty 0) (by rw [gap_one];exact one_pos)
    simpa [gap_one] using y
  rw [height_zero _ _ (by omega),Pi.single_eq_of_ne e]

lemma draw_one (h : Allowed N r) (q : 1 ≤ N) (v : Fin 1 → ZMod (2*r)) (x : Body 1) :
    draw h q v x = turn h (v 0) (tip (by omega : 2*0 < N)) := by
  have e : diagram v x = (turn h (v 0) (tip (by omega : 2*0 < N))).val := by
    rw [diagram_one]
    funext j
    rw [turn_val]
    by_cases g : j=0 <;> simp [tip,pole,g]
  apply Subtype.ext
  change unit N (diagram v x) = _
  rw [e,unit_val]

lemma draw_vertex (h : Allowed N r) (q : n ≤ N)
    (v : Fin n → ZMod (2*r)) (i : Fin n) :
    draw h q v (StdSimplex.single i) = turn h (v i) (tip (by have := i.isLt; omega : 2*0 < N)) := by
  let f : Fin 1 ↪o Fin n := ⟨⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩,
    by intro a b;rw [Subsingleton.elim a b];simp⟩
  have e := DFunLike.congr_fun (draw_map h q (by have := i.isLt; omega : 1 ≤ N) v f) (StdSimplex.single 0)
  rw [ContinuousMap.comp_apply,draw_one] at e
  have p : reindex f (StdSimplex.single 0) = StdSimplex.single i :=
    StdSimplex.map_single 0 f
  rw [p] at e
  exact e

end CyclicBar.Geo
