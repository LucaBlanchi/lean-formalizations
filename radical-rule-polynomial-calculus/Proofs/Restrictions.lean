module
public import Proofs.Reduce
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace RadicalPC.Size
open MvPolynomial Finset
variable {σ U Ω K : Type} [Field K] [DecidableEq U] [Fintype U] [Fintype Ω]

open scoped Classical
/-- At each of k distinct coordinates at least one requested literal has to survive. -/
theorem count_survivors (π : σ → U) (good : σ → Finset Ω) (b : ℕ)
    (hg : ∀ i, (good i).card ≤ b) (s : Finset σ) (k : ℕ)
    (hs : k ≤ (s.image π).card) :
    #{w : U → Ω | ∀ i ∈ s, w (π i) ∈ good i} ≤ b^k * Fintype.card Ω ^ (Fintype.card U - k) := by
  classical
  obtain ⟨t,ht,htk⟩ := exists_subset_card_eq hs
  have hc : ∀ u ∈ t, ∃ i ∈ s, π i = u := fun u hu => mem_image.mp (ht hu)
  let A (u : U) : Finset Ω := if h : u ∈ t then good (hc u h).choose else univ
  calc
    _ ≤ (Fintype.piFinset A).card := by
      apply card_le_card
      intro w hw
      have hw' := (mem_filter.mp hw).2
      apply Fintype.mem_piFinset.mpr
      intro u
      unfold A
      split
      · next h =>
          have he := (hc u h).choose_spec
          simpa only [he.2] using hw' _ he.1
      · exact mem_univ _
    _ ≤ ∏ u : U, if u ∈ t then b else Fintype.card Ω := by
      rw [Fintype.card_piFinset]
      apply prod_le_prod
      intro u _
      by_cases h : u ∈ t
      · simpa only [A,h,↓reduceDIte,↓reduceIte] using hg (hc u h).choose
      · simp [A,h]
    _ = _ := by
      rw [prod_ite]
      have h : (univ.filter fun u => u ∉ t) = tᶜ := by ext; simp
      simp [h,card_compl,htk]

theorem find_restriction (π : σ → U) (good : σ → Finset Ω) (b : ℕ)
    (hg : ∀ i, (good i).card ≤ b) (S : Finset (σ →₀ ℕ)) (k : ℕ)
    (hk : k ≤ Fintype.card U) (hS : S.card * b^k < Fintype.card Ω ^ k) [Nonempty Ω] :
    ∃ w : U → Ω, ∀ e ∈ S, (e.support.image π).card < k ∨ ∃ i ∈ e.support, w (π i) ∉ good i := by
  classical
  let T := S.filter fun e => k ≤ (e.support.image π).card
  let B (e : σ →₀ ℕ) := univ.filter fun w : U → Ω => ∀ i ∈ e.support, w (π i) ∈ good i
  have h : (T.biUnion B).card < Fintype.card (U → Ω) := by
    calc
      _ ≤ ∑ e ∈ T, (B e).card := card_biUnion_le
      _ ≤ ∑ _e ∈ T, b^k * Fintype.card Ω ^ (Fintype.card U - k) :=
        sum_le_sum fun e he => count_survivors π good b hg _ k (mem_filter.mp he).2
      _ = T.card * b^k * Fintype.card Ω ^ (Fintype.card U - k) := by
        rw [sum_const,smul_eq_mul,mul_assoc]
      _ < Fintype.card Ω ^ k * Fintype.card Ω ^ (Fintype.card U - k) :=
        Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt
          (Nat.mul_le_mul_right _ (card_filter_le S _)) hS) (pow_pos Fintype.card_pos _)
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le hk,Fintype.card_fun]
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card (show (T.biUnion B).card < #(univ : Finset (U → Ω)) by simpa using h)
  refine ⟨w, fun e he => ?_⟩
  by_contra! hbad
  exact hw (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hbad.1⟩,mem_filter.mpr ⟨mem_univ _,hbad.2⟩⟩)

end RadicalPC.Size
