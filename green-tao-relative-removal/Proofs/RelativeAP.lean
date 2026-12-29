module
public import Proofs.Uniform
public import Proofs.Transfer
@[expose] public section
noncomputable section
namespace SimplexRemoval.AP
open Filter Function Finset Box Stone Topology
open scoped BigOperators
variable {J R : Type} [Fintype J] [DecidableEq J] [CommRing R] [Fintype R]

omit [Fintype J] [Fintype R] in
theorem test_face {i : J} {g : (J → R) → ℝ} (h : Test i g) : Face i g := by
  intro x z
  have e : update x i z = x + Pi.single i (z-x i) := by
    funext j
    by_cases p : j = i
    · simp [p]
    simp [p]
  exact (congrArg g e).trans (h _ _)

omit [Fintype J] [Fintype R] in
theorem face_test {i : J} {g : (J → R) → ℝ} (h : Face i g) : Test i g := by
  intro x z
  have e : x + Pi.single i z = update x i (x i+z) := by
    funext j
    by_cases p : j = i
    · simp [p]
    simp [p]
  exact (congrArg g e).trans (h _ _)

theorem majorant_removal (J : Type) [Fintype J] [DecidableEq J] {M : ℝ} (hM : 0 ≤ M) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (R : Type) [CommRing R] [Fintype R] (c : J → R) (ν : R → ℝ),
      Near (fun i x => ν (form c i x)) γ → Removal c ν M γ := by
  classical
  obtain ⟨γ,hγ,w⟩ := Stone.uniform J hM
  refine ⟨γ,hγ,?_⟩
  intro R _ _ c ν e A q hq t s h
  let a (i : J) (x : J → R) := if form c i x ∈ A then (1:ℝ) else 0
  have u : Supported (fun i x => ν (form c i x)) a q M := by
    refine ⟨fun i => test_face ?_,?_,hq,t,?_,fun i g m => h i g (face_test m)⟩
    · intro x z; simp only [a,omit_coordinate]
    · intro i x; unfold a; split <;> simp
    · intro x b i; simp [a,s x b i]
  refine (w R _ _ _ e u).trans_eq ?_
  unfold simplex observe
  apply expect_congr rfl
  intro x _
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by by_cases y : form c i x ∈ A <;> simp [a,y]

theorem relative_szemeredi {X : ℕ → Type} [∀ n, CommRing (X n)] [∀ n, Fintype (X n)]
    {c : ∀ n, J → X n} {i j : J} (hc : ∀ n, c n j = c n i + 1)
    {ν : ∀ n, X n → ℝ} (l : LinearForms atTop (fun n k x => ν n (form (c n) k x)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ f : X n → ℝ,
      (∀ a, 0 ≤ f a) → (∀ a, f a ≤ ν n a) → δ ≤ 𝔼 a, f a →
        ε ≤ (𝔼 a, 𝔼 d, ∏ k, f (a + c n k * d)) ∧
        ((𝔼 a, f a ^ Fintype.card J / Fintype.card (X n)) < ε →
          ∃ a d, d ≠ (0 : X n) ∧ ∀ k, 0 < f (a + c n k * d)) := by
  classical
  obtain ⟨γ,hγ,w⟩ := majorant_removal J (by positivity : 0 ≤ 1/(δ/2))
  refine ⟨(δ/4)^Fintype.card J * γ, by positivity,?_⟩
  filter_upwards [eventually_near l hγ,(l.mean i).eventually
    (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with n hn he f hf g d
  have h : (𝔼 a, ν n a) ≤ 2 := (form_uniform (hc n) i (ν n)).symm.trans_le (le_of_lt he)
  exact ⟨transfer_ap (hc n) hf g hδ d h (w _ _ _ hn),
    progressions (hc n) hf g hδ d h (w _ _ _ hn)⟩
end SimplexRemoval.AP
