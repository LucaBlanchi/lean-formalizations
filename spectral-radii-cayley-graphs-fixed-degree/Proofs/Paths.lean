module
public import Proofs.Pattern
public import Proofs.Erasure
@[expose] public section
open List
namespace SpectralRadii
variable {P : Type*} [Group P]

/-- Word displacement in the projected tree, including idle steps. -/
def disp (s : Letter → P) (w : List Letter) := (w.map s).prod

@[simp] theorem disp_append (s : Letter → P) (a b : List Letter) :
    disp s (a ++ b) = disp s a * disp s b := by simp [disp]

@[simp] theorem disp_cons (s : Letter → P) (i : Letter) (w : List Letter) :
    disp s (i :: w) = s i * disp s w := by simp [disp]

/-- Locations of all uses of the distinguished toggle symbol. -/
def traceAt (s : Letter → P) (u : Letter) (p : P) : List Letter → List P
  | [] => []
  | i :: w => if i = u then p :: traceAt s u p w else traceAt s u (p * s i) w

theorem extract {s : Letter → P} {u : Letter} (hu : s u = 1) {p x : P} {xs : List P}
    {w : List Letter} (h : x :: xs <+ traceAt s u p w) :
    ∃ a b, w = a ++ u :: b ∧ p * disp s a = x ∧ xs <+ traceAt s u x b := by
  induction w generalizing p with
  | nil => simp [traceAt] at h
  | cons i w ih =>
    rw [traceAt] at h
    suffices (x :: xs <+ traceAt s u (p * s i) w) ∨
        (i = u ∧ x = p ∧ xs <+ traceAt s u x w) by
      rcases this with H | ⟨rfl,rfl,ht⟩
      · obtain ⟨a,b,rfl,ha,hb⟩ := ih H
        exact ⟨i::a,b,rfl,by rw [disp_cons,← mul_assoc,ha],hb⟩
      · exact ⟨[],w,rfl,by simp [disp],ht⟩
    split at h
    · next he =>
        subst i
        rw [hu,mul_one]
        rcases sublist_cons_iff.mp h with H|⟨ys,e,ht⟩
        · exact Or.inl H
        · cases e
          exact Or.inr ⟨rfl,rfl,ht⟩
    · exact Or.inl h

def alternating (u : Letter) (a b : List Letter) :=
  (u :: a) ++ (u :: b) ++ (u :: a) ++ (u :: b)

theorem alternating_length {n : ℕ} (u : Letter) {a b : List Letter}
    (ha : a.length = n) (hb : b.length = n) : (alternating u a b).length = 4*n+4 := by
  simp [alternating,ha,hb]; omega

theorem trace_subsequence {s : Letter → P} {u : Letter} (hu : s u = 1)
    {w : List Letter} (loop : disp s w = 1) {x y : P}
    (h : [x,y,x,y] <+ traceAt s u 1 w)
    {a b : List Letter}
    (ha : ∀ l, disp s l = x⁻¹*y → a <+ l) (hb : ∀ l, disp s l = y⁻¹*x → b <+ l) :
    ∃ w', alternating u a b <+ w' ∧ w' ~r w := by
  obtain ⟨p,w₁,rfl,hp,h₁⟩ := extract hu h
  obtain ⟨q,w₂,rfl,hq,h₂⟩ := extract hu h₁
  obtain ⟨r,w₃,rfl,hr,h₃⟩ := extract hu h₂
  obtain ⟨v,z,rfl,hv,_⟩ := extract hu h₃
  rw [one_mul] at hp
  have hz : y * disp s z = 1 := by
    simp only [disp_append,disp_cons,hu,one_mul,hp,← mul_assoc,hq,hr,hv] at loop
    exact loop
  have hz' : disp s (z ++ p) = y⁻¹*x := by
    rw [disp_append,hp,eq_inv_mul_iff_mul_eq,← mul_assoc,hz,one_mul]
  have sub := ((((ha q (eq_inv_mul_iff_mul_eq.mpr hq)).cons_cons u).append
    ((hb r (eq_inv_mul_iff_mul_eq.mpr hr)).cons_cons u)).append
    ((ha v (eq_inv_mul_iff_mul_eq.mpr hv)).cons_cons u)).append ((hb _ hz').cons_cons u)
  refine ⟨_,?_,isRotated_append (l' := p)⟩
  simpa [alternating,append_assoc] using sub

end SpectralRadii

namespace SpectralRadii
variable {P G : Type*} [Group P] [Group G]

theorem swap_alternating (u : Letter) (a b : List Letter) :
    alternating u a b ~r alternating u b a := by
  simpa only [alternating,append_assoc] using
    (isRotated_append (l := (u::a)) (l' := (u::b) ++ (u::a) ++ (u::b)))

theorem reverse_start {u : Letter} {a b w : List Letter}
    (h : ∃ w', alternating u b a <+ w' ∧ w' ~r w) :
    ∃ w', alternating u a b <+ w' ∧ w' ~r w := by
  obtain ⟨w',hsub,hrot⟩ := h
  have H : Relation.Comp List.IsRotated List.Sublist (alternating u a b) w' :=
    ⟨_,swap_alternating _ _ _,hsub⟩
  rw [List.comp_isRotated_sublist] at H
  obtain ⟨v,hv,hr⟩ := H
  exact ⟨v,hv,hr.trans hrot⟩

/-- Adding the translates of a single undirected edge forces a cyclic
subsequence in every newly trivial word. Here the two geodesics are given
by their subsequence property. -/
theorem new_edge_pattern {s : Letter → P} {u : Letter} (hu : s u = 1)
    {w : List Letter} (loop : disp s w = 1) {v : P} {a b : List Letter}
    (ha : ∀ l, disp s l = v → a <+ l) (hb : ∀ l, disp s l = v⁻¹ → b <+ l)
    {R S : P → P → Prop}
    (edges : ∀ x y, S x y → ¬ R x y → x⁻¹*y = v ∨ y⁻¹*x = v)
    (red : Erases S (traceAt s u 1 w)) (g : P → G)
    (inv : ∀ x, g x * g x = 1) (comm : ∀ x y, R x y → Commute (g x) (g y))
    (fail : ((traceAt s u 1 w).map g).prod ≠ 1) :
    ∃ w', alternating u a b <+ w' ∧ w' ~r w := by
  have aux (x y : P) (he : x⁻¹*y = v)
      (halt : [x,y,x,y] <+ traceAt s u 1 w ∨ [y,x,y,x] <+ traceAt s u 1 w) :
      ∃ w', alternating u a b <+ w' ∧ w' ~r w := by
    have hr : y⁻¹*x = v⁻¹ := by simp [← he]
    rcases halt with h|h
    · exact trace_subsequence hu loop h (he.symm ▸ ha) (hr.symm ▸ hb)
    · exact reverse_start (trace_subsequence hu loop h (hr.symm ▸ hb) (he.symm ▸ ha))
  obtain ⟨x,y,hxy,hbad,halt⟩ := alternating_of_failure (R := R) red g inv comm fail
  rcases edges x y hxy hbad with he | he
  · exact aux x y he halt
  · exact aux y x he halt.symm

end SpectralRadii
