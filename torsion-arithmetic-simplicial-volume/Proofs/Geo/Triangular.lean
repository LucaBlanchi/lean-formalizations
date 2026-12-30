module

public import Proofs.Geo.Schur
public import Proofs.Geo.MassOrder

/-! Triangular contractions of a diagonal matrix over the p-adic field. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

lemma det_layered [DecidableEq I] (D : Matrix I I ℚ_[p]) (b : I → ℕ)
    (h : ∀ i j, b i ≤ b j → i ≠ j → D i j = 0) : D.det = ∏ i, D i i := by
  have t : Dᵀ.BlockTriangular b := by
    intro i j w
    exact h j i w.le (fun q => w.ne (congrArg b q))
  rw [←det_transpose,t.det]
  refine Eq.trans ?_ (prod_fiberwise_of_maps_to
    (g:=b) (s:=univ) (t:=univ.image b) (fun i hi => mem_image_of_mem b hi) (fun i => D i i))
  refine prod_congr rfl fun a _ => ?_
  have e : Dᵀ.toSquareBlock b a = diagonal (fun i : {i // b i = a} => D i i) := by
    ext i j
    rw [toSquareBlock_def,of_apply,transpose_apply,diagonal_apply]
    split
    · subst j;rfl
    rename_i d
    exact h _ _ (j.property.trans i.property.symm).le (fun q => d (Subtype.ext q.symm))
  rw [e,det_diagonal]
  exact (prod_subtype _ (p:=fun i => b i = a) (by simp) (fun i => D i i)).symm

def matrixEval (F : I → J → ℚ_[p]) (G : I → J → ℚ_[p]) (c : J → ℚ_[p]) (i j : I) :=
  ∑ l, F i l * (c l * G j l)

omit [Fintype I] in
lemma det_restrict (F G : I → J → ℚ_[p]) (c : J → ℚ_[p]) (b : I → ℕ)
    (hf : ∀ i j, ‖F i j‖ ≤ 1) (hg : ∀ i j, ‖G i j‖ ≤ 1)
    (h : ∀ i j, b i ≤ b j → i ≠ j → matrixEval F G c i j = 0)
    (s : Finset I) (t : ℝ) (ht : 0 < t) :
    ∏ i ∈ s, ‖matrixEval F G c i i‖ / t ≤ ∏ j, max 1 (‖c j‖ / t) := by
  let X : Matrix s J ℚ_[p] := Matrix.of fun i j => F i j
  let Y : Matrix J s ℚ_[p] := Matrix.of fun j i => G i j
  let D := X * (diagonal c * Y)
  have e (i j : s) : D i j = matrixEval F G c i j := by
    unfold D;rw [mul_apply];simp [matrixEval,X,Y]
  have z := schur_bound X Y c (fun _ _ => hf _ _) (fun _ _ => hg _ _) t ht
  change ‖D.det‖ ≤ _ at z
  have g : D.det = ∏ i, D i i := det_layered D (fun i => b i) (fun i j u v =>
    (e _ _).trans (h _ _ u (fun q => v (Subtype.ext q))))
  rw [g,norm_prod] at z
  simp only [e] at z
  rw [prod_subtype s (p:=(· ∈ s)) (fun _ => Iff.rfl),prod_div_distrib,prod_const,
    card_univ,div_le_iff₀ (by positivity)]
  exact z

lemma table_bound (F G : I → J → ℚ_[p]) (c : J → ℚ_[p]) (b : I → ℕ)
    (hf : ∀ i j, ‖F i j‖ ≤ 1) (hg : ∀ i j, ‖G i j‖ ≤ 1)
    (h : ∀ i j, b i ≤ b j → i ≠ j → matrixEval F G c i j = 0) :
    ∑ i, ‖matrixEval F G c i i‖ ≤ ∑ j, ‖c j‖ := by
  apply majorized _ _ _ (fun i => norm_nonneg _) (fun j => norm_nonneg _)
  intro t ht
  let s := univ.filter (fun i => t < ‖matrixEval F G c i i‖)
  have z := det_restrict F G c b hf hg h s t ht
  have e : ∏ i, max 1 (‖matrixEval F G c i i‖ / t) ≤ ∏ j, max 1 (‖c j‖ / t) := by
    apply le_trans _ z
    rw [←prod_subset (subset_univ s) (f:=fun i => max 1 (‖matrixEval F G c i i‖ / t))
      (fun i _ w => max_eq_left ((div_le_one ht).mpr (not_lt.mp fun v =>
        w (mem_filter.mpr ⟨mem_univ _,v⟩))))]
    exact le_of_eq (prod_congr rfl fun i hi => max_eq_right
      ((one_le_div ht).mpr (mem_filter.mp hi).2.le))
  have a : ∀ x : ℝ, 0 < max 1 x := fun x => zero_lt_one.trans_le (le_max_left _ _)
  have q := Real.log_le_log (prod_pos fun _ _ => a _) e
  rw [Real.log_prod (fun _ _ => (a _).ne'),Real.log_prod (fun _ _ => (a _).ne')] at q
  exact q

end CapVolume
