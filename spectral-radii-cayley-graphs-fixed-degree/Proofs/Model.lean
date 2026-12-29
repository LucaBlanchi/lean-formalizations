module
public import Proofs.Tree
@[expose] public section
open List Filter Topology
namespace SpectralRadii

variable {P : Type} [Group P]

theorem Erases.lift {X : Type*} {R S : X → X → Prop} {w : List X} (h : Erases R w)
    (hs : ∀ x ∈ w, ∀ y ∈ w, R x y → S x y) : Erases S w := by
  induction h with
  | empty => exact .empty
  | cancel a b c x hb _ ih =>
    refine .cancel a b c x ?_ (ih ?_)
    · exact fun y hy => hs x (by simp) y (by simp [hy]) (hb y hy)
    · have sub : a ++ b ++ c <+ a ++ x :: (b ++ x :: c) := by
        rw [List.append_assoc]
        exact ((List.Sublist.refl a).append (((List.Sublist.refl b).append
          ((List.Sublist.refl c).cons x)).cons x))
      exact fun i hi j hj => hs i (sub.subset hi) j (sub.subset hj)

/-- Topology of the edge parameters. -/
structure Parameters (E : Bits → Set P) : Prop where
  growing : Monotone E
  localTest : ∀ x v, ∀ᶠ y in 𝓝 x, v ∈ E y ↔ v ∈ E x

variable {E : Bits → Set P}
theorem Parameters.stable (H : Parameters E) (x : Bits) (w : List P) :
    ∀ᶠ y in 𝓝 x, Erases (edge (E y)) w ↔ Erases (edge (E x)) w := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ w, ∀ j ∈ w, edge (E y) i j ↔ edge (E x) i j := by
    refine (eventually_all_finite w.finite_toSet).mpr fun i _ =>
      (eventually_all_finite w.finite_toSet).mpr fun j _ => ?_
    exact ((H.localTest x (i⁻¹*j)).and (H.localTest x (j⁻¹*i))).mono fun y hy =>
      or_congr hy.1 hy.2
  exact he.mono fun y hy =>
    ⟨fun h => h.lift (fun i hi j hj => (hy i hi j hj).mp),
     fun h => h.lift (fun i hi j hj => (hy i hi j hj).mpr)⟩

/-- Each column projects to a tree with idle steps and one distinguished
toggle. For a single marking repeat the same column 65 times. -/
structure Columns (P : Type) [Group P] where
  allowed : Set Letter
  s : Letter → Letter → P
  u : Letter → Letter
  idle : ∀ j, s j (u j) = 1
  tree : ∀ j, TreeMarking (s j)

namespace Columns
variable (C : Columns P)

def closes (D : Set P) (w : List Letter) : Prop :=
  (∀ i ∈ w, i ∈ C.allowed) ∧ (∀ j, disp (C.s j) w = 1) ∧
  ∀ j, Erases (edge D) (traceAt (C.s j) (C.u j) 1 w)

noncomputable def words (E : Bits → Set P) : Words := by
  classical
  exact fun x l => Finset.univ.filter fun w : Fin l → Letter => C.closes (E x) (ofFn w)

@[simp] theorem mem_words (E : Bits → Set P) (x : Bits) {l} (w : Fin l → Letter) :
    w ∈ C.words E x l ↔ C.closes (E x) (ofFn w) := by
  classical
  simp [words]

theorem returns (H : Parameters E) : Returns (C.words E) where
  empty x := by
    refine ⟨fun _ => 0, (C.mem_words E x _).mpr ?_⟩
    rw [ofFn_zero]
    exact ⟨by simp,fun _ => by simp [disp],fun _ => .empty⟩
  stable l x := by
    have H' : ∀ᶠ y in 𝓝 x, ∀ w : Fin l → Letter, ∀ j,
        Erases (edge (E y)) (traceAt (C.s j) (C.u j) 1 (ofFn w)) ↔
        Erases (edge (E x)) (traceAt (C.s j) (C.u j) 1 (ofFn w)) :=
      eventually_all.mpr fun w => eventually_all.mpr fun j => H.stable _ _
    apply H'.mono
    intro y hy
    ext w
    rw [mem_words,mem_words]
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' (hy w)
  quotient x y h l := by
    intro w hw
    obtain ⟨ha,hd,hr⟩ := (C.mem_words E x w).mp hw
    exact (C.mem_words E y w).mpr ⟨ha,hd,fun j => (hr j).lift fun _ _ _ _ h' =>
      Or.imp (fun hv => H.growing h hv) (fun hv => H.growing h hv) h'⟩

end Columns

/-- The input from the graph product normal form. Any word with no reduction
can be detected by involutions respecting the prescribed commutations. -/
def NormalForm (D : Set P) : Prop :=
  ∀ w, ¬ Erases (edge D) w →
    ∃ (G : Type) (_ : Group G) (g : P → G),
      (∀ x, g x * g x = 1) ∧ (∀ x y, edge D x y → Commute (g x) (g y)) ∧
      (w.map g).prod ≠ 1

theorem Columns.force (C : Columns P) {x y : Bits} {v : P} {n : ℕ}
    (hn : NormalForm (E x)) (he : E y = insert v (E x))
    (hv : ∀ j, ∃ a : List Letter, a.length = n ∧ Reduced (C.s j) a ∧ disp (C.s j) a = v) :
    Forced (C.words E) x y (4*n+4) := by
  choose a ha hr hd using hv
  apply forced_of_cyclic (fun j => alternating (C.u j) (a j) (a j).reverse)
    (fun j => alternating_length _ (ha j) (by simp [ha])) (by omega)
  intro l w hw
  rw [Finset.mem_sdiff,mem_words,mem_words] at hw
  obtain ⟨⟨allow,hloop,red⟩,fail⟩ := hw
  have someFail : ¬ ∀ j, Erases (edge (E x)) (traceAt (C.s j) (C.u j) 1 (ofFn w)) :=
    fun h => fail ⟨allow,hloop,h⟩
  obtain ⟨j,hj⟩ := not_forall.mp someFail
  obtain ⟨G,inst,g,inv,comm,hg⟩ := hn _ hj
  rw [he,← hd j] at red
  exact ⟨j,new_edge_pattern (C.idle j) (hloop j) ((C.tree j).subsequence (hr j))
    ((C.tree j).return_path (hr j)) (fun _ _ => inserted) (red j) g inv comm hg⟩

end SpectralRadii
