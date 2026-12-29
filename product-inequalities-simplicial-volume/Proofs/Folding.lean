module

public import Proofs.Vanishing

@[expose] public section
open Convexity
namespace ProductVolume.Singular
noncomputable section

abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin n)

variable {n : ℕ}

theorem wt_nonneg (s : Delta n) (i : Fin n) : 0 ≤ s.weights i := s.nonneg i

theorem wt_sum (s : Delta n) : ∑ i, s.weights i = 1 :=
  (Finsupp.sum_fintype s.weights (fun _ x => x) (by simp)).symm.trans s.total

def mkDelta (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1) : Delta n where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg := fun i => hf i
  total := (Finsupp.sum_fintype _ _ (by simp)).trans hs

@[simp] theorem mkDelta_apply (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1)
    (i : Fin n) : (mkDelta f hf hs).weights i = f i := rfl

theorem wt_face (s : Delta n) (i : Fin (n+1)) (j : Fin n) :
    (s.map i.succAbove).weights (i.succAbove j) = s.weights j := by
  rw [StdSimplex.weights_map,Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]

theorem wt_omit (s : Delta n) (i : Fin (n+1)) :
    (s.map i.succAbove).weights i = 0 := by
  rw [StdSimplex.weights_map,Finsupp.mapDomain_of_notMem_range]
  rintro ⟨j,h⟩
  exact i.succAbove_ne j h

theorem is_on_face (s : Delta (n+1)) (h : s.weights 0 = 0) :
    ∃ t : Delta n, t.map (0 : Fin (n+1)).succAbove = s := by
  refine ⟨mkDelta (fun i => s.weights i.succ) (fun i => wt_nonneg _ _) ?_, ?_⟩
  · simpa only [Fin.sum_univ_succ,h,zero_add] using wt_sum s
  · apply StdSimplex.ext
    apply Finsupp.ext
    intro i
    cases i using Fin.cases with
    | zero => rw [wt_omit,h]
    | succ i =>
      have h0 := wt_face
        (mkDelta (fun i : Fin n => s.weights i.succ) (fun i => wt_nonneg _ _)
          (by simpa only [Fin.sum_univ_succ,h,zero_add] using wt_sum s)) 0 i
      rw [Fin.succAbove_zero] at *
      exact h0

/-- Barycentric fold, leaving the two adjacent boundary faces unchanged. -/
def baryFold (s : Delta (n+3)) : Delta (n+2) :=
  mkDelta (Fin.cases |s.weights 0 - s.weights 1|
    (Fin.cases (s.weights 2 + 2 * min (s.weights 0) (s.weights 1))
      (fun i : Fin n => s.weights i.succ.succ.succ))) (by
        intro i
        cases i using Fin.cases with
        | zero => exact abs_nonneg _
        | succ i =>
          cases i using Fin.cases with
          | zero => exact add_nonneg (wt_nonneg _ _) (mul_nonneg (by norm_num)
              (le_min (wt_nonneg _ _) (wt_nonneg _ _)))
          | succ i => exact wt_nonneg _ _) (by
        have h := wt_sum s
        simp only [Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ] at *
        change s.weights 0 + (s.weights 1 + (s.weights 2 + _)) = 1 at h
        rcases le_total (s.weights 0) (s.weights 1) with e|e
        · rw [abs_of_nonpos (sub_nonpos.mpr e), min_eq_left e]; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr e), min_eq_right e]; linarith)

theorem baryFold_cont : Continuous (@baryFold n) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+2))).continuous_iff]
  apply continuous_pi
  intro i
  change Continuous (fun s : Delta (n+3) => (baryFold s).weights i)
  cases i using Fin.cases with
  | zero =>
    simp only [baryFold,mkDelta_apply,Fin.cases_zero]
    fun_prop
  | succ i =>
    cases i using Fin.cases <;>
      simp only [baryFold,mkDelta_apply,Fin.cases_succ,Fin.cases_zero] <;> fun_prop

theorem baryFold_face (s : Delta (n+2)) (i : Fin (n+3)) (hi : i = 0 ∨ i = 1) :
    baryFold (s.map i.succAbove) = s := by
  have H : |(s.map i.succAbove).weights 0 - (s.map i.succAbove).weights 1| = s.weights 0 ∧
      min ((s.map i.succAbove).weights 0) ((s.map i.succAbove).weights 1) = 0 := by
    have e := wt_face s i 0
    rcases hi with rfl|rfl
    · change (s.map _).weights 1 = _ at e
      rw [wt_omit,e,zero_sub,abs_neg,abs_of_nonneg (wt_nonneg _ _),min_eq_left (wt_nonneg _ _)]
      trivial
    · change (s.map _).weights 0 = _ at e
      rw [wt_omit,e,sub_zero,abs_of_nonneg (wt_nonneg _ _),min_eq_right (wt_nonneg _ _)]
      trivial
  have K (a : Fin (n+1)) : (s.map i.succAbove).weights a.succ.succ = s.weights a.succ := by
    rw [← wt_face s i a.succ]
    have e : i.succAbove a.succ = a.succ.succ := by
      exact Fin.succAbove_of_le_castSucc _ _ (by rcases hi with rfl|rfl; exact Nat.zero_le _; exact Nat.succ_pos a.val)
    rw [e]
  apply StdSimplex.ext
  apply Finsupp.ext
  intro j
  cases j using Fin.cases with
  | zero => exact H.1
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      simp only [baryFold,mkDelta_apply,Fin.cases_succ,Fin.cases_zero,H.2,mul_zero,add_zero]
      exact K 0
    | succ j => exact K j.succ

variable {X : Type*} [TopologicalSpace X]

def edge (a : C(Delta (n+2),X)) :=
  (singular X).res a (0 : Fin (n+2)).succAbove

theorem foldSeam (a b : C(Delta (n+2),X)) (h : edge a = edge b)
    (s : Delta (n+3)) (he : s.weights 0 = s.weights 1) : a (baryFold s) = b (baryFold s) := by
  obtain ⟨t,ht⟩ := is_on_face (baryFold s) (by simp only [baryFold,mkDelta_apply,Fin.cases_zero,
    he,sub_self,abs_zero])
  rw [← ht]
  exact DFunLike.congr_fun h t

def glue (a b : C(Delta (n+2),X)) (h : edge a = edge b) : C(Delta (n+3),X) where
  toFun s := if s.weights 0 ≤ s.weights 1 then a (baryFold s) else b (baryFold s)
  continuous_toFun := by
    exact Continuous.if_le (a.continuous.comp baryFold_cont) (b.continuous.comp baryFold_cont)
      (by fun_prop) (by fun_prop) (foldSeam a b h)

theorem glue_left (a b : C(Delta (n+2),X)) (h : edge a = edge b) :
    (singular X).res (glue a b h) (0 : Fin (n+3)).succAbove = a := by
  ext s
  change glue a b h (s.map (0 : Fin (n+3)).succAbove) = a s
  simp only [glue, ContinuousMap.coe_mk,wt_omit, ite_eq_left (wt_nonneg _ _),baryFold_face s _ (Or.inl rfl)]

theorem glue_right (a b : C(Delta (n+2),X)) (h : edge a = edge b) :
    (singular X).res (glue a b h) (1 : Fin (n+3)).succAbove = b := by
  ext s
  change glue a b h (s.map (1 : Fin (n+3)).succAbove) = b s
  unfold glue
  simp only [ContinuousMap.coe_mk]
  split
  · rename_i hle
    rw [foldSeam a b h _ (le_antisymm hle (by rw [wt_omit]; exact wt_nonneg _ _)),
      baryFold_face s _ (Or.inr rfl)]
  · rw [baryFold_face s _ (Or.inr rfl)]

end
end ProductVolume.Singular
