module
public import Proofs.Pencil.Canonical
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K : Type} [Field K] {r : ℕ}

/-- A square array constant along diagonals, with both boundary conditions. -/
theorem diagonal (a : Fin (r+1) → Fin (r+1) → K)
    (step : ∀ i j : Fin r, a i.succ j.succ = a i.castSucc j.castSucc)
    (left : ∀ j : Fin r, a 0 j.succ = 0)
    (right : ∀ j : Fin r, a (Fin.last r) j.castSucc = 0)
    (i j : Fin (r+1)) : a i j = if j = i then a 0 0 else 0 := by
  have above (u v : Fin (r+1)) (h : u < v) : a u v = 0 := by
    induction u using Fin.induction generalizing v with
    | zero =>
      cases v using Fin.cases with
      | zero => omega
      | succ t => exact left t
    | succ u ih =>
      cases v using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _)) h |>.elim
      | succ t => rw [step]; exact ih _ (by simpa using h)
  have below (u v : Fin (r+1)) (h : v < u) : a u v = 0 := by
    induction u using Fin.reverseInduction generalizing v with
    | last =>
      cases v using Fin.lastCases with
      | last => omega
      | cast t => exact right t
    | cast u ih =>
      cases v using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _)) h |>.elim
      | cast t => rw [← step]; exact ih _ (by simpa using h)
  split
  · next h =>
      subst j
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [step,ih]
  next h => rcases lt_or_gt_of_ne h with h|h; exact below i j h; exact above i j h

abbrev Stab (K : Type) [Field K] (r : ℕ) :=
  { T : Space K r ≃ₗ[K] Space K r // iso (A K r) (A K r) T ∧ iso (B K r) (B K r) T }

variable (T : Stab K r)

theorem chain_step (i : Fin r) (v : Space K r) :
    (B K r).val (T.val (e K i.succ)) v = (A K r).val (T.val (e K i.castSucc)) v := by
  obtain ⟨x,rfl⟩ := T.val.surjective v
  rw [T.property.2,T.property.1,A_e,B_e]

theorem chain_zero (v : Space K r) : (B K r).val (T.val (e K 0)) v = 0 := by
  obtain ⟨x,rfl⟩ := T.val.surjective v
  rw [T.property.2,B_zero]

theorem chain_last (v : Space K r) : (A K r).val (T.val (e K (Fin.last r))) v = 0 := by
  obtain ⟨x,rfl⟩ := T.val.surjective v
  rw [T.property.1,A_last]

def factor := (T.val (e K 0)).1 0

theorem image_e (i : Fin (r+1)) : T.val (e K i) = factor T • e K i := by
  apply Prod.ext
  · funext j
    have h := diagonal (fun u v => (T.val (e K u)).1 v)
      (fun a b => by simpa using chain_step T a (f K b))
      (fun b => by simpa using chain_zero T (f K b))
      (fun b => by simpa using chain_last T (f K b)) i j
    simp [e,Pi.single_apply,factor] at h ⊢
    simpa [mul_ite] using h
  · change _ = factor T • (0 : Fin r → K)
    rw [smul_zero]
    funext j
    induction i using Fin.induction generalizing j with
    | zero =>
      have he := chain_zero T (e K j.succ)
      rw [skew _ (e K j.succ),B_e,neg_eq_zero] at he
      exact he
    | succ i ih =>
      have he := chain_step T i (e K j.succ)
      rw [skew _ (e K j.succ),B_e,skew (A K r) (e K j.succ),neg_inj] at he
      rw [he]
      generalize j.succ = u
      cases u using Fin.lastCases with
      | last => exact A_last _
      | cast t => rw [A_e]; exact ih _

theorem factor_ne : factor T ≠ 0 := by
  intro h
  have he := image_e T 0
  rw [h,zero_smul,map_eq_zero_iff T.val T.val.injective] at he
  have hh := congrArg (fun x : Space K r => x.1 0) he
  simp [e] at hh

end WordTests.Pencil
