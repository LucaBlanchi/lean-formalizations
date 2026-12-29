module
public import Proofs.Concrete
public import Proofs.Normal

@[expose] public section
open Function Classical
namespace SpectralRadii
noncomputable section

abbrev Lamp (P : Type) := Equiv.Perm (Stacks.Store P)
abbrev World (P : Type) := P × Lamp P
abbrev Wheels (P : Type) := Letter → Equiv.Perm (World P)
variable {P : Type} [Group P] (C : Columns P) (D : Set P)

def forward (j i : Letter) (z : World P) : World P :=
  if i = C.u j then (z.1,z.2 * Stacks.toggle (edge D) z.1)
  else (z.1 * C.s j i,z.2)

theorem twice (j i : Letter) : Involutive (forward C D j i) := by
  rintro ⟨p,r⟩
  by_cases h : i = C.u j
  · simp [forward,h,mul_assoc,Stacks.invol]
  · simp [forward,h,mul_assoc,(C.tree j).invol]

def letterMark (i : Letter) : Wheels P := fun j => Involutive.toPerm _ (twice C D j i)

theorem mark_sq (i : Letter) : letterMark C D i * letterMark C D i = 1 := by
  funext j
  exact Equiv.ext (twice C D j i)

theorem evaluate (j : Letter) (w : List Letter) (p : P) (r : Lamp P) :
    ((disp (letterMark C D) w)⁻¹ j) (p,r) =
    (p * disp (C.s j) w, r * ((traceAt (C.s j) (C.u j) p w).map (Stacks.toggle (edge D))).prod) := by
  induction w generalizing p r with
  | nil => simp [disp,traceAt]
  | cons i l ih =>
    rw [disp_cons,mul_inv_rev,Pi.mul_apply,Equiv.Perm.mul_apply]
    change ((disp (letterMark C D) l)⁻¹ j) (forward C D j i (p,r)) = _
    by_cases h : i = C.u j
    · simp only [forward,h,ite_true,ih]; simp [traceAt,C.idle,mul_assoc]
    · simp only [forward,h,ite_false,ih]; simp [traceAt,h,mul_assoc]

theorem trace_translate (j : Letter) (w : List Letter) (g p : P) :
    traceAt (C.s j) (C.u j) (g*p) w =
      (traceAt (C.s j) (C.u j) p w).map (g * ·) := by
  induction w generalizing p with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i = C.u j <;> simp [traceAt,h,mul_assoc,ih]

theorem real_mark_allowed (w : List Letter) (h : ∀ i ∈ w, i ∈ C.allowed) :
    disp (letterMark C D) w = 1 ↔ C.closes D w := by
  have sym : ∀ i j, edge D i j → edge D j i := fun _ _ e => e.symm
  constructor
  · intro he
    have H (j : Letter) := evaluate C D j w 1 1
    simp [he] at H
    exact ⟨h,fun j => (H j).1.symm,fun j => Stacks.reduction sym _ (H j).2.symm⟩
  · rintro ⟨_,hd,ht⟩
    apply inv_eq_one.mp
    funext j
    apply Equiv.ext
    rintro ⟨g,r⟩
    rw [evaluate,hd,mul_one]
    have e := trace_translate C j w g 1
    rw [mul_one] at e
    rw [e,List.map_map,erasure_transfer (R := edge D) (ht j)
      (fun _ _ hp hn => (hn hp).elim) (Stacks.toggle (edge D) ∘ (g * ·)) (fun _ => Stacks.invol _ _) ?_,mul_one]
    · rfl
    · intro a b hab
      apply Stacks.commute _ sym
      simpa [edge] using hab


theorem real_mark (h : C.allowed = Set.univ) (w : List Letter) :
    disp (letterMark C D) w = 1 ↔ C.closes D w :=
  real_mark_allowed _ _ _ (by simp [h])

theorem real_distinct {r : Color → P} (h : layout true C r) :
    Injective (letterMark C D) ∧ ∀ i, letterMark C D i ≠ 1 := by
  have test (i k : Letter) (e : letterMark C D i = letterMark C D k) : i = k := by
    let j := 32-i
    have hi : C.u j = i := by simpa [j] using (h.2.2.2 j).1
    by_contra hk
    have hs := congrArg (fun (t : Wheels P) => (t j (1,1)).2) e
    change (forward C D j i (1,1)).2 = (forward C D j k (1,1)).2 at hs
    simp [forward,hi,Ne.symm hk] at hs
    have hn := Stacks.grow (R := edge D) (w := [1]) (by
      rintro ⟨a,b,c,x,he,_⟩
      have hh := congrArg List.length he
      simp only [List.length_append,List.length_cons,List.length_nil] at hh
      omega)
    have hx := hn.1 1
    simp [Stacks.run,hs,Stacks.zeroStore] at hx
  refine ⟨fun _ _ => test _ _,?_⟩
  intro i e
  let j := place 0-i
  have h0 : C.s j i = r 0 := by simpa [j] using (h.2.2.2 j).2.1 0
  have hn : i ≠ C.u j := by
    intro he
    exact h.2.1 0 (h0.symm.trans (by rw [he,C.idle]))
  have hs := congrArg (fun (t : Wheels P) => (t j (1,1)).1) e
  change (forward C D j i (1,1)).1 = 1 at hs
  exact h.2.1 0 (by simpa [forward,hn,h0] using hs)

end
end SpectralRadii
