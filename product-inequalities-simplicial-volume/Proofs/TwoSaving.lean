module

public import Proofs.Growth
public import Proofs.Saving

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain Saving

variable {F : Path 4 3 5 → ℝ} {T : ℝ}

set_option maxHeartbeats 800000 in
theorem Table.six_rules (h : Table F T) :
    Rules (fun a b c d e => F ![a,b,c,d,e]) T where
  bound _ _ _ _ _ := h.bound _
  ab a b c d e := by
    have H := h.skew ![a,b,c,d,e]
    rw [←neg_eq_iff_eq_neg,←H]
    congr 1
    funext j
    fin_cases j <;> rfl
  bd a b c d e h0 := by
    have H := h.perm 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      ![a,b,c,d,e] (by
        obtain ⟨h1,h2,h3,h4,h5⟩ := h0
        intro j; fin_cases j <;> assumption)
    rw [←neg_eq_iff_eq_neg,←H]
    congr 1
    funext j
    fin_cases j <;> rfl
  absent i a b c d e h0 := by
    apply h.absent i
    obtain ⟨h1,h2,h3,h4,h5⟩ := h0
    intro j; fin_cases j <;> assumption
  s0 a b c d e := by
    rw [←neg_eq_iff_eq_neg,←h.alt 0 1 (by decide)]
    congr 1
    funext j
    fin_cases j <;> rfl
  s1 a b c d e := by
    rw [←neg_eq_iff_eq_neg,←h.alt 1 2 (by decide)]
    congr 1
    funext j
    fin_cases j <;> rfl
  s2 a b c d e := by
    rw [←neg_eq_iff_eq_neg,←h.alt 2 3 (by decide)]
    congr 1
    funext j
    fin_cases j <;> rfl
  s3 a b c d e := by
    rw [←neg_eq_iff_eq_neg,←h.alt 3 4 (by decide)]
    congr 1
    funext j
    fin_cases j <;> rfl
  closed a b c d e f := by
    have H := h.closed ![a,b,c,d,e,f]
    let u : Path 4 3 6 := ![a,b,c,d,e,f]
    have h0 : u ∘ (0 : Fin 6).succAbove = ![b,c,d,e,f] := by funext j; fin_cases j <;> rfl
    have h1 : u ∘ (1 : Fin 6).succAbove = ![a,c,d,e,f] := by funext j; fin_cases j <;> rfl
    have h2 : u ∘ (2 : Fin 6).succAbove = ![a,b,d,e,f] := by funext j; fin_cases j <;> rfl
    have h3 : u ∘ (3 : Fin 6).succAbove = ![a,b,c,e,f] := by funext j; fin_cases j <;> rfl
    have h4 : u ∘ (4 : Fin 6).succAbove = ![a,b,c,d,f] := by funext j; fin_cases j <;> rfl
    have h5 : u ∘ (5 : Fin 6).succAbove = ![a,b,c,d,e] := by funext j; fin_cases j <;> rfl
    change (∑ i : Fin 6, (-1:ℝ)^i.val * F (u ∘ i.succAbove)) = 0 at H
    rw [Fin.sum_univ_six,h0,h1,h2,h3,h4,h5] at H
    norm_num at H
    linarith only [H]

theorem Table.two_two (h : Table F T) : |readHalf F (stair 3 3 5)| ≤ 9/2*T := by
  have H := Saving.six h.six_rules
  simp only [stair,map_zero,map_add,map_smul,smul_eq_mul,smul_zero,
    add_zero,zero_add]
  repeat first | rw [X_basis] | rw [Y_basis] | rw [half_basis]
  norm_num
  have e0 : reindexRows (anchor 1) (pathX (pathX (pathY (pathY (fun _ => (0,0) : Path 1 1 1))))) = ![C0,B0,D0,D1,D2] := by decide
  have e1 : reindexRows (anchor 1) (pathX (pathY (pathY (pathX (fun _ => (0,0) : Path 1 1 1))))) = ![C0,B0,B1,B2,D2] := by decide
  have e2 : reindexRows (anchor 1) (pathX (pathY (pathX (pathY (fun _ => (0,0) : Path 1 1 1))))) = ![C0,B0,B1,D1,D2] := by decide
  have e3 : reindexRows (anchor 1) (pathY (pathX (pathX (pathY (fun _ => (0,0) : Path 1 1 1))))) = ![C0,C1,B1,D1,D2] := by decide
  have e4 : reindexRows (anchor 1) (pathY (pathX (pathY (pathX (fun _ => (0,0) : Path 1 1 1))))) = ![C0,C1,B1,B2,D2] := by decide
  have e5 : reindexRows (anchor 1) (pathY (pathY (pathX (pathX (fun _ => (0,0) : Path 1 1 1))))) = ![C0,C1,C2,B2,D2] := by decide
  rw [e0,e1,e2,e3,e4,e5]
  convert H using 2
  ring

theorem Table.two (q : ℕ) {G : Path 4 (q+3) (q+5) → ℝ} (t : 0 ≤ T) (h : Table G T) :
    |readHalf G (stair 3 (q+3) (q+5))| ≤ (((q+4).choose 2 : ℝ) - 3/2) * T := by
  induction q with
  | zero =>
    convert h.two_two using 2
    norm_num [Nat.choose]
  | succ q ih =>
    exact Table.grow (p := 1) (q := q+2) (n := q+4) t (by omega) h (ih h.step)

end
end ProductVolume.Singular
