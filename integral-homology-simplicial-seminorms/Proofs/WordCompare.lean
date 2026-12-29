module

public import Proofs.WordModel

@[expose] public section

namespace ZeroSeminorm.Words

variable {G : Type} [Group G] (A : Names G)

theorem tally_perm {α : Type} (x y : List α) : tally x = tally y ↔ x.Perm y := by
  classical
  have E (l : List α) (a : α) : tally l a = (l.count a : ℤ) := by
    induction l with
    | nil => simp [tally]
    | cons b l ih =>
      rw [show tally (b::l) = Finsupp.single b 1 + tally l by simp [tally],
        Finsupp.add_apply,ih,Finsupp.single_apply,List.count_cons]
      by_cases h : b = a <;> simp [h,add_comm]
  rw [Finsupp.ext_iff,List.perm_iff_count]
  simp only [E,Int.natCast_inj]

theorem same_perm {α β : Type} [Nonempty α] (f : α → β) (x y : List α) :
    (x.map f).Perm (y.map f) ↔
      ∃ (a b : List (α × α)), a.map Prod.fst = x ∧ b.map Prod.fst = y ∧
        (a.map Prod.snd).Perm (b.map Prod.snd) ∧ ∀ t ∈ a ++ b, f t.1 = f t.2 := by
  constructor
  · intro h
    let g (i : α) := (i,Function.invFun f (f i))
    refine ⟨x.map g,y.map g,by simp [g,Function.comp_def],by simp [g,Function.comp_def],?_,?_⟩
    · simpa [g,Function.comp_def] using h.map (Function.invFun f)
    · rw [← List.map_append]
      intro t ht
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      exact (Function.invFun_eq ⟨i,rfl⟩).symm
  · rintro ⟨a,b,rfl,rfl,h,g⟩
    have H (l : List (α × α)) (hl : ∀ t ∈ l, t ∈ a ++ b) :
        (l.map Prod.fst).map f = (l.map Prod.snd).map f := by
      rw [List.map_map,List.map_map]
      exact List.map_congr_left (fun t ht => g t (hl t ht))
    rw [H a (fun t ht => by simp [ht]),H b (fun t ht => by simp [ht])]
    exact h.map f

theorem coords_test : CE (fun a : (Atom × Atom) × ℕ =>
    coords A a.2 a.1.1 = coords A a.2 a.1.2) := by
  have t : CE (fun b : ℕ × (Atom × Atom) × ℕ =>
      (A.read (b.2.1.1.getD 0 0))⁻¹ * A.read (b.2.1.1.getD (b.1+1) 0) =
      (A.read (b.2.1.2.getD 0 0))⁻¹ * A.read (b.2.1.2.getD (b.1+1) 0)) := by
    have h : Primrec (fun b : ℕ × (Atom × Atom) × ℕ => b.2.1) :=
      Primrec.fst.comp Primrec.snd
    have d := Primrec.list_getD (0:ℕ)
    have z : Primrec (fun _ : ℕ × (Atom × Atom) × ℕ => 0) := Primrec.const 0
    have s := Primrec.nat_add.comp (Primrec.fst (β := (Atom × Atom) × ℕ)) (Primrec.const 1)
    exact A.test.comp (((d.comp (Primrec.fst.comp h) z).pair (d.comp (Primrec.fst.comp h) s)).pair
      ((d.comp (Primrec.snd.comp h) z).pair (d.comp (Primrec.snd.comp h) s)))
  refine (t.allList (Primrec.list_range.comp Primrec.snd)).of_iff ?_
  intro a
  exact ⟨fun h => funext (fun i => h i.val (List.mem_range.mpr i.isLt)),
    fun h i hi => congrFun h ⟨i,List.mem_range.mp hi⟩⟩

abbrev Pairs := List (Atom × Atom)
abbrev Data := ℕ × Expr

theorem zero_test : CE (fun p : Data => value A p.1 p.2 = 0) := by
  let T := Data × Pairs × Pairs
  have l : Primrec (fun p : T => p.2.1) := Primrec.fst.comp Primrec.snd
  have r : Primrec (fun p : T => p.2.2) := Primrec.snd.comp Primrec.snd
  have x : Primrec (fun p : T => p.1.2) := Primrec.snd.comp Primrec.fst
  have L : Primrec (fun p : Pairs => p.map Prod.fst) :=
    Primrec.list_map (g := fun (_ : Pairs) (q : Atom × Atom) => q.1) Primrec.id (Primrec₂.mk (Primrec.fst.comp Primrec.snd))
  have R : Primrec (fun p : Pairs => p.map Prod.snd) :=
    Primrec.list_map (g := fun (_ : Pairs) (q : Atom × Atom) => q.2) Primrec.id (Primrec₂.mk (Primrec.snd.comp Primrec.snd))
  have m : CE (fun p : (Atom × Atom) × T =>
      coords A p.2.1.1 p.1.1 = coords A p.2.1.1 p.1.2) :=
    (coords_test A).comp (Primrec.fst.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
  have Z := (basic (Primrec.eq.comp (L.comp l) (Primrec.fst.comp x))).and
    ((basic (Primrec.eq.comp (L.comp r) (Primrec.snd.comp x))).and
      ((basic ((perm_test Atom).comp (R.comp l) (R.comp r))).and
        (m.allList (Primrec.list_append.comp l r))))
  refine Z.ex.of_iff ?_
  intro a
  simp only [value,sub_eq_zero,expand,tally_perm,same_perm,Prod.exists]

end ZeroSeminorm.Words
