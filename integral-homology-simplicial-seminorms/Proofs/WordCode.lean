module

public import Proofs.WordFaces

@[expose] public section

namespace ZeroSeminorm.Words

open Primrec

theorem plus_pr : Primrec₂ plus := Primrec₂.mk <|
  (list_append.comp (fst.comp fst) (fst.comp snd)).pair
    (list_append.comp (snd.comp fst) (snd.comp snd))

theorem opp_pr : Primrec opp := snd.pair fst

theorem mass_pr : Primrec mass := nat_add.comp (list_length.comp fst) (list_length.comp snd)

theorem bundle_pr {α β : Type} [Primcodable α] [Primcodable β] {l : α → List β}
    {f : α → β → Expr} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun a => bundle (l a) (f a)) :=
  (list_flatMap hl (fst.comp₂ hf)).pair (list_flatMap hl (snd.comp₂ hf))

theorem copies_pr : Primrec₂ copies := by
  have P : Primrec₂ (fun (t : ℕ × Expr) (_ : ℕ) => t.2) := Primrec₂.mk (snd.comp fst)
  exact Primrec₂.mk (bundle_pr (list_range.comp fst) P)

theorem drop_pr : Primrec (fun p : (ℕ × Atom) × ℕ => dropVertex p.1.1 p.1.2 p.2) := by
  unfold dropVertex
  apply list_map (list_range.comp (nat_add.comp (fst.comp fst) (const 1)))
  apply Primrec₂.mk
  exact (list_getD 0).comp (snd.comp (fst.comp fst))
    (Primrec.ite (nat_lt.comp snd (snd.comp fst)) snd (nat_add.comp snd (const 1)))

theorem face_pr : Primrec₂ (fun (t : ℕ × Atom) (i : ℕ) => face t.1 t.2 i) := by
  apply Primrec₂.mk
  have l := list_cons.comp drop_pr (const [])
  exact Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
    (l.pair (const [])) ((const []).pair l)

theorem faces_pr : Primrec₂ faces :=
  Primrec₂.mk (bundle_pr (list_range.comp (nat_add.comp fst (const 2))) face_pr)

theorem border_pr : Primrec₂ border := by
  have h : Primrec₂ (fun (t : Data) a => faces t.1 a) :=
    Primrec₂.mk (faces_pr.comp (fst.comp fst) snd)
  exact Primrec₂.mk (plus_pr.comp (bundle_pr (fst.comp snd) h)
    (opp_pr.comp (bundle_pr (snd.comp snd) h)))

variable {G : Type} [Group G] (A : Names G)

theorem test_cycles : CE (fun a : Data =>
    Digits.lower G ℤ a.1 (value A (a.1+1) a.2) = 0) := by
  refine ((zero_test A).comp (fst.pair (border_pr.comp fst snd))).of_iff ?_
  intro a
  simp only [border_value]

theorem test_boundaries : CE (fun a : Data =>
    ∃ y : Expr, Digits.lower G ℤ a.1 (value A (a.1+1) y) = value A a.1 a.2) := by
  have t : Primrec (fun p : Data × Expr =>
      (p.1.1,plus (border p.1.1 p.2) (opp p.1.2))) :=
    (fst.comp fst).pair (plus_pr.comp (border_pr.comp (fst.comp fst) snd)
      (opp_pr.comp (snd.comp fst)))
  refine ((zero_test A).comp t).ex.of_iff ?_
  intro a
  simp only [value_plus,border_value,value_opp,← sub_eq_add_neg,sub_eq_zero]

/-- A test asks whether the real cost at degree n is strictly below p/(q+1). -/
abbrev Query := Data × ℕ × ℕ
abbrev Witness := ℕ × Expr × Expr

def Accepts (q : Query) (w : Witness) : Prop :=
  mass w.2.2 * (q.2.2 + 1) < (w.1+1) * q.2.1 ∧
  value A q.1.1 (plus (copies (w.1+1) q.1.2)
    (opp (plus (border q.1.1 w.2.1) w.2.2))) = 0

theorem test_cut : CE (fun q => ∃ w, Accepts A q w) := by
  let T := Query × Witness
  have n : Primrec (fun a : T => a.1.1.1) := fst.comp (fst.comp fst)
  have x : Primrec (fun a : T => a.1.1.2) := snd.comp (fst.comp fst)
  have p : Primrec (fun a : T => a.1.2.1) := fst.comp (snd.comp fst)
  have q : Primrec (fun a : T => a.1.2.2 + 1) := nat_add.comp (snd.comp (snd.comp fst)) (const 1)
  have d : Primrec (fun a : T => a.2.1 + 1) := nat_add.comp (fst.comp snd) (const 1)
  have y : Primrec (fun a : T => a.2.2.1) := fst.comp (snd.comp snd)
  have z : Primrec (fun a : T => a.2.2.2) := snd.comp (snd.comp snd)
  exact ((basic (nat_lt.comp (nat_mul.comp (mass_pr.comp z) q) (nat_mul.comp d p))).and
    ((zero_test A).comp (n.pair (plus_pr.comp (copies_pr.comp d x)
      (opp_pr.comp (plus_pr.comp (border_pr.comp n y) z)))))).ex

end ZeroSeminorm.Words
