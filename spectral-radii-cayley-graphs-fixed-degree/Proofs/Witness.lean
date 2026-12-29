module
public import Proofs.Model
public import Mathlib.GroupTheory.Perm.Basic
@[expose] public section
open List
namespace SpectralRadii
variable {P : Type} [Group P]

theorem four_iff {D : Set P} {v : P} (hv : v ≠ 1) :
    Erases (edge D) [1,v,1,v] ↔ edge D 1 v := by
  classical
  constructor
  · intro h
    by_contra hn
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let g : P → Equiv.Perm (Fin 3) := fun x => if x = 1 then a else if x = v then b else 1
    have invol (x) : g x * g x = 1 := by
      unfold g; split
      · exact Equiv.swap_mul_self _ _
      split
      · exact Equiv.swap_mul_self _ _
      · simp
    have comm (x y) (e : edge D x y) : Commute (g x) (g y) := by
      have hn' : ¬ edge D v 1 := fun eh => hn (Or.symm eh)
      unfold g
      split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;>
        first | exact Commute.refl _ | exact Commute.one_left _ | exact Commute.one_right _ |
          solve | subst_vars; contradiction
    have H := erasure_transfer (R := edge D) h (fun _ _ h1 h2 => (h2 h1).elim) g invol comm
    have hne : a (b (a (b 0))) ≠ 0 := by decide
    apply hne
    simpa [g,hv,Equiv.Perm.mul_apply] using congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) H
  · intro h
    exact .cancel [] [v] [v] 1 (by simpa) (.cancel [] [] [] v (by simp) .empty)

theorem trace_append (s : Letter → P) (u : Letter) (hu : s u = 1) (p : P)
    (a b : List Letter) :
    traceAt s u p (a ++ b) = traceAt s u p a ++ traceAt s u (p * disp s a) b := by
  induction a generalizing p with
  | nil => simp [traceAt,disp]
  | cons i l ih =>
    by_cases h : i = u
    · simp [h,traceAt,hu,ih]
    · simp [traceAt,h,ih,mul_assoc]

theorem trace_empty {u : Letter} (s : Letter → P) (p : P) {a : List Letter} (hn : u ∉ a) :
    traceAt s u p a = [] := by
  induction a generalizing p with
  | nil => rfl
  | cons i l ih =>
    simp at hn
    simp [traceAt,Ne.symm hn.1,ih _ hn.2]

def testWord (u : Letter) (a : List Letter) := alternating u a a.reverse

theorem disp_test {u : Letter} {s : Letter → P} (T : TreeMarking s)
    (hu : s u = 1) (a : List Letter) : disp s (testWord u a) = 1 := by
  simp [testWord,alternating,hu,T.reverse]

theorem trace_test {u : Letter} {s : Letter → P} (T : TreeMarking s)
    (hu : s u = 1) {a : List Letter} (hn : u ∉ a) :
    traceAt s u 1 (testWord u a) = [1,disp s a,1,disp s a] := by
  have hn' : u ∉ a.reverse := by simpa
  simp only [testWord,alternating,trace_append s u hu,disp_append,disp_cons,
    traceAt,ite_true,hu,one_mul,T.reverse,mul_inv_cancel,trace_empty _ _ hn,
    trace_empty _ _ hn']
  rfl

theorem trivial_projection {t u : Letter} {s : Letter → P} (ht : s t = 1)
    (a : List Letter) (ha : ∀ i ∈ a, s i = 1) (D : Set P) :
    Erases (edge D) (traceAt s u 1 (testWord t a)) := by
  let b := (t::a) ++ (t::a.reverse)
  have he : testWord t a = b ++ b := by simp [testWord,b,alternating,append_assoc]
  have hid (i) (hi : i ∈ b) : s i = 1 := by
    simp [b] at hi
    grind
  have pair (w : List Letter) (hh : ∀ i ∈ w, s i = 1) :
      ∃ n, traceAt s u 1 w = replicate n (1:P) := by
    induction w with
    | nil => exact ⟨0,rfl⟩
    | cons i l ih =>
      obtain ⟨n,hn⟩ := ih (fun j hj => hh _ (mem_cons_of_mem _ hj))
      rw [traceAt]
      split
      · exact ⟨n+1,by rw [hn,replicate_succ]⟩
      · exact ⟨n, by rw [hh i (by simp),mul_one,hn]⟩
  have even (n : ℕ) : Erases (edge D) (replicate (n+n) (1:P)) := by
    induction n with
    | zero => exact .empty
    | succ n ih =>
      rw [show n+1+(n+1) = n+n+1+1 by omega,replicate_succ,replicate_succ]
      exact .cancel [] [] _ 1 (by simp) ih
  have hdisp : disp s b = 1 := by
    unfold disp
    rw [map_congr_left (g := fun _ => 1) hid]; simp
  by_cases hu : s u = 1
  · obtain ⟨n,hn⟩ := pair b hid
    rw [he,trace_append s u hu,hdisp,mul_one,hn,← replicate_add]
    exact even _
  · rw [trace_empty _ _ (by rw [he]; simp [show u ∉ b from fun h => hu (hid _ h)])]
    exact .empty

end SpectralRadii


namespace SpectralRadii
variable {P : Type} [Group P]
omit [Group P] in
theorem Erases.append {R : P → P → Prop} {a b : List P} (ha : Erases R a)
    (hb : Erases R b) : Erases R (a ++ b) := by
  induction ha with
  | empty => exact hb
  | cancel c d e x h _ ih =>
    simpa only [append_assoc,cons_append] using
      Erases.cancel c d (e ++ b) x h (by simpa only [append_assoc] using ih)

omit [Group P] in
theorem Erases.mirror {R : P → P → Prop} (a : List P) :
    Erases R (a ++ a.reverse) := by
  induction a using List.reverseRecOn with
  | nil => exact .empty
  | append_singleton a x ih =>
    simpa [append_assoc] using Erases.cancel a [] a.reverse x (by simp) (by simpa using ih)

theorem trace_reverse {s : Letter → P} {u : Letter} (T : TreeMarking s) (hu : s u = 1)
    (p : P) (a : List Letter) :
    traceAt s u (p * disp s a) a.reverse = (traceAt s u p a).reverse := by
  induction a generalizing p with
  | nil => simp [traceAt]
  | cons i l ih =>
    rw [reverse_cons,trace_append s u hu,disp_cons,← mul_assoc,ih,T.reverse,
      mul_assoc (p * s i),mul_inv_cancel,mul_one]
    by_cases h : i = u
    · simp [traceAt,h,hu]
    · simp [traceAt,h]

theorem hidden_toggle {t u : Letter} {s : Letter → P} (T : TreeMarking s) (hu : s u = 1)
    (ht : s t = 1) (hne : t ≠ u) (a : List Letter) (D : Set P) :
    Erases (edge D) (traceAt s u 1 (testWord t a)) := by
  let b := (t::a) ++ (t::a.reverse)
  have he : testWord t a = b ++ b := by simp [testWord,b,alternating,append_assoc]
  have hb : disp s b = 1 := by simp [b,ht,T.reverse]
  have hr : Erases (edge D) (traceAt s u 1 b) := by
    unfold b
    rw [trace_append s u hu,disp_cons,ht,one_mul]
    simp only [traceAt,hne,ite_false,ht,mul_one]
    rw [trace_reverse T hu]
    exact .mirror _
  rw [he,trace_append s u hu,hb,mul_one]
  exact hr.append hr

namespace Columns
variable (C : Columns P)

attribute [local instance] SpectralRadii.letterCount in
/-- Off the distinguished column, either the toggle disappears or all
moving letters disappear. Identical columns allow the ordinary marking. -/
def Isolated (a : List Letter) : Prop :=
  C.u 0 ∈ C.allowed ∧ (∀ i ∈ a, i ∈ C.allowed) ∧ Reduced (C.s 0) a ∧
  ∀ j, (C.s j = C.s 0 ∧ C.u j = C.u 0) ∨
    (C.s j (C.u 0) = 1 ∧ C.u 0 ≠ C.u j) ∨
    (∀ i ∈ a, C.s j i = 1 ∧ i ≠ C.u j)

theorem test_closes {D : Set P} {a : List Letter} (hi : C.Isolated a)
    (hv : disp (C.s 0) a ≠ 1) :
    C.closes D (testWord (C.u 0) a) ↔ edge D 1 (disp (C.s 0) a) := by
  obtain ⟨hu,ha,hr,hj⟩ := hi
  have hn : C.u 0 ∉ a := fun h => hr.1 _ h (C.idle 0)
  have hd (j) (h : ∀ i ∈ a, C.s j i = 1 ∧ i ≠ C.u j) : disp (C.s j) a = 1 := by
    unfold disp
    rw [map_congr_left (g := fun _ => 1) (fun i hi => (h i hi).1)]; simp
  constructor
  · intro h
    have H := h.2.2 0
    rw [trace_test (C.tree 0) (C.idle 0) hn] at H
    exact (four_iff hv).mp H
  · intro he
    refine ⟨?_,?_,?_⟩
    · intro i h
      simp [testWord,alternating] at h
      grind
    · intro j
      rcases hj j with ⟨h,_⟩|⟨h,_⟩|h
      · rw [h]; exact disp_test (C.tree 0) (C.idle 0) _
      · exact disp_test (C.tree j) h _
      · simp only [testWord,alternating,disp_append,disp_cons,(C.tree j).reverse,hd j h,
          inv_one,mul_one,(C.tree j).invol,one_mul]
    · intro j
      rcases hj j with ⟨h,h'⟩|⟨h,h'⟩|h
      · rw [h,h',trace_test (C.tree 0) (C.idle 0) hn]
        exact (four_iff hv).mpr he
      · exact hidden_toggle (C.tree j) (C.idle j) h h' _ _
      · by_cases eq : C.u 0 = C.u j
        · rw [eq]
          exact trivial_projection (C.idle j) _ (fun i hi => (h i hi).1) _
        · have hn' : C.u j ∉ a := fun hm => (h _ hm).2 rfl
          rw [trace_empty _ _ (by simp [testWord,alternating,Ne.symm eq,hn'])]
          exact .empty

end Columns
end SpectralRadii

namespace SpectralRadii
variable {P : Type} [Group P]

theorem testWord_inj {a b : List Letter} {u : Letter} (he : a.length = b.length)
    (h : testWord u a = testWord u b) : a = b := by
  have recov (l : List Letter) : ((testWord u l).tail.take l.length) = l := by
    simp [testWord,alternating,append_assoc]
  exact (recov a).symm.trans (by rw [h,he,recov])

theorem Columns.witnesses (C : Columns P) {E : Bits → Set P} {x y : Bits} {n b : ℕ}
    (a : (Fin b → Bool) → List Letter) (hi : Function.Injective a)
    (hl : ∀ i, (a i).length = n) (hiso : ∀ i, C.Isolated (a i))
    (hf : ∀ i, disp (C.s 0) (a i) ≠ 1)
    (old : ∀ i, ¬ edge (E x) 1 (disp (C.s 0) (a i)))
    (new : ∀ i, edge (E y) 1 (disp (C.s 0) (a i))) :
    Witnesses (C.words E) x y (4*n+4) b := by
  have encode (i) : ∃ w : Fin (4*n+4) → Letter, ofFn w = testWord (C.u 0) (a i) := by
    have length : (testWord (C.u 0) (a i)).length = 4*n+4 :=
      alternating_length _ (hl i) (by simp [hl])
    exact ⟨_,(ofFn_congr length (testWord (C.u 0) (a i)).get).symm.trans (ofFn_get _)⟩
  choose f h using encode
  refine ⟨f,?_,?_⟩
  · intro i j he
    apply hi
    apply testWord_inj (u := C.u 0) ((hl i).trans (hl j).symm)
    rw [← h,← h,he]
  · intro i
    rw [Finset.mem_sdiff,mem_words,mem_words,h,C.test_closes (hiso i) (hf i),
      C.test_closes (hiso i) (hf i)]
    exact ⟨new i,old i⟩

end SpectralRadii
