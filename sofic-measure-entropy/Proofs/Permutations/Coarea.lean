module
public import Proofs.Permutations.Edges

@[expose] public noncomputable section
namespace SoficEntropy.Permutations
open Function Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] {n j l : ℕ}
open Equiv
variable {a b : Perm V}

theorem step {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) (r : ℝ) (hr₀ : 0 ≤ r)
    (hr : ∀ i ∈ posSet u, r ≤ u i) :
    ((exits a b (posSet u)).card : ℝ) * r + variation a b (cut u r) ≤ variation a b u := by
  have he := sum_le_sum (s := (univ : Finset V))
    fun v _ => drop_edge (a := a) (b := b) hu r hr₀ hr v
  rw [sum_add_distrib,← sum_filter] at he
  simpa only [variation,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] using he

theorem decompose {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) (r : ℝ) (hr₀ : 0 ≤ r)
    (hr : ∀ i ∈ posSet u, r ≤ u i) :
    ∑ i, u i = ((posSet u).card : ℝ) * r + ∑ i, cut u r i := by
  have he (v : V) : u v = (if v ∈ posSet u then r else 0) + cut u r v := by
    by_cases h : v ∈ posSet u
    · simp [cut,h,max_eq_left (sub_nonneg.mpr (hr v h))]
    · have h0 := le_antisymm (not_lt.mp (mt pos_iff.mpr h)) (hu v)
      simp [cut,h,h0,hr₀]
  conv_lhs => arg 2; ext x; rw [he x]
  rw [sum_add_distrib,← sum_filter]
  simp

theorem coarea (he : expands (fun _ => ()) a b 256) {u : V → ℝ}
    (hu : ∀ v, 0 ≤ u v) (h : 2 * (posSet u).card ≤ Fintype.card V) :
    ∑ v, u v ≤ 256 * variation a b u := by
  by_cases hs : (posSet u).Nonempty
  · obtain ⟨v,hv,hr⟩ := exists_min_image _ u hs
    have hr₀ := pos_iff.mp hv
    have hss : posSet (cut u (u v)) ⊂ posSet u := by
      constructor
      · intro w hw
        rw [pos_iff, cut, lt_max_iff] at hw
        rw [pos_iff]
        rcases hw with e|e <;> linarith
      · intro h'
        have hh := pos_iff.mp (h' hv)
        simp [cut] at hh
    have hs' := card_lt_card hss
    have ih := coarea he (u := cut u (u v)) (fun w => le_max_right _ _) (by omega)
    have hx : (posSet u).card ≤ 256 * (exits a b (posSet u)).card :=
      he.2 () _ (by simp [colour]) (by simpa [colour] using h)
    have hx' : ((posSet u).card:ℝ) ≤ 256 * (exits a b (posSet u)).card := by exact_mod_cast hx
    rw [decompose hu _ hr₀.le hr]
    linarith [step (a := a) (b := b) hu _ hr₀.le hr, mul_le_mul_of_nonneg_right hx' hr₀.le]
  · have hz (v : V) : u v = 0 := le_antisymm
      (not_lt.mp fun h => hs ⟨v,pos_iff.mpr h⟩) (hu v)
    simp [variation,hz]
termination_by (posSet u).card

end SoficEntropy.Permutations
