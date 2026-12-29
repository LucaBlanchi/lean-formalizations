module

public import Proofs.ShiftRealization

@[expose] public section

namespace ZeroSeminorm.Polar

open Finset Filter Topology Encoding

abbrev State := ℕ → ℤ

def steady (h : State) : Point := fun _ j => (0,h j)
def pulse (w h k : State) : Point :=
  fun t j => (if t = 0 then w j else 0,if t ≤ 0 then h j else k j)

def fits (D : Data) (h : State) := ∀ j, |h j| ≤ margin D D.r j

variable {D : Data} {w h k : State}

theorem dot_small (D : Data) (v : Rows) (j : ℕ) (hw : ∀ i, |w i| ≤ 1) :
    |dot v j w| ≤ margin D v j := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hw _).trans (le_add_of_nonneg_right (by positivity)))
    (abs_nonneg _)

theorem steady_mem (hh : fits D h) : steady h ∈ space D := by
  constructor
  · intro t j
    refine ⟨?_,hh j,?_⟩ <;> simp [height,steady,primary,dot]
  · intro j a b hab
    simp only [bound,primary,steady,dot,mul_zero,sum_const_zero,abs_zero]
    have := margin_nonneg D D.u j
    have := sub_nonneg.mpr hab
    positivity

theorem pulse_mem (HR : ∀ i, 1 ≤ D.R i) (hw : ∀ i, |w i| ≤ 1)
    (hh : fits D h) (hk : fits D k) (H : ∀ j, k j - h j = dot D.r j w) :
    pulse w h k ∈ space D := by
  have E (v : Rows) (j : ℕ) (t : ℤ) :
      dot v j (primary (pulse w h k) t) = if t=0 then dot v j w else 0 := by
    by_cases h : t=0 <;> simp [dot,primary,pulse,h]
  constructor
  · intro t j
    refine ⟨?_,?_,?_⟩
    · simp only [primary,pulse]
      split
      · exact (hw j).trans (by exact_mod_cast HR j)
      · simp
    · simp only [height,pulse];split
      · exact hh j
      · exact hk j
    · rw [E]
      rcases lt_trichotomy t 0 with ht|ht|ht
      · simp [height,pulse,ht.le,show t+1 ≤ 0 by omega,ht.ne]
      · simp [height,pulse,ht,H]
      · simp [height,pulse,ht.not_ge,show ¬t+1 ≤ 0 by omega,ht.ne']
  · intro j a b hab
    simp only [bound,E,sum_ite_eq']
    have hv : |if 0 ∈ Ico a b then dot D.u j w else 0| ≤ margin D D.u j := by
      split
      · exact dot_small _ _ _ hw
      · simpa using margin_nonneg D D.u j
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr hab)))

theorem pulse_before (w h k : State) :
    Tendsto (fun j => shift j (pulse w h k)) atBot (𝓝 (steady h)) := by
  refine tendsto_pi_nhds.mpr fun t => ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot (-t)] with j hj
  funext i
  simp [steady,pulse,shift,show t+j ≠ 0 by omega,show t+j ≤ 0 by omega]

theorem pulse_after (w h k : State) :
    Tendsto (fun j => shift j (pulse w h k)) atTop (𝓝 (steady k)) := by
  refine tendsto_pi_nhds.mpr fun t => ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (-t)] with j hj
  funext i
  simp [steady,pulse,shift,show t+j ≠ 0 by omega,show ¬t+j ≤ 0 by omega]

theorem memory {F : Point → ℤ} (hf : ContinuousOn F (space D)) :
    ∃ n : ℕ, ∀ x ∈ space D, ∀ y ∈ space D,
      (∀ j < n, ∀ t, x t j = y t j) → F x = F y := by
  have : CompactSpace (space D) := isCompact_iff_compactSpace.mp (compact D)
  let S (n : ℕ) : Set (space D × space D) :=
    {p | F p.1.val ≠ F p.2.val ∧ ∀ j < n, ∀ t, p.1.val t j = p.2.val t j}
  have closed (n : ℕ) : IsClosed (S n) := by
    have c := continuousOn_iff_continuous_domRestrict.mp hf
    have c' (j : ℕ) (t : ℤ) : Continuous (fun x : space D => x.val t j) :=
      (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
    have H : IsClosed {p : space D × space D | F p.1.val ≠ F p.2.val} :=
      (isClosed_discrete ({p : ℤ × ℤ | p.1 ≠ p.2})).preimage
        ((c.comp continuous_fst).prodMk (c.comp continuous_snd))
    apply H.inter
    apply closed_all
    intro j
    by_cases hj : j < n
    · simp only [hj,true_implies]
      apply closed_all;intro t
      exact isClosed_eq ((c' j t).comp continuous_fst) ((c' j t).comp continuous_snd)
    · simp [hj]
  by_contra! h
  have hn (n : ℕ) : (S n).Nonempty := by
    obtain ⟨x,hx,y,hy,e,t⟩ := h n
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),t,e⟩
  have hm (n : ℕ) : S (n+1) ⊆ S n :=
    fun p hp => ⟨hp.1,fun j hj => hp.2 j (by omega)⟩
  obtain ⟨⟨x,y⟩,hm⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hm hn (closed 0).isCompact closed
  have hp := Set.mem_iInter.mp hm
  exact (hp 0).1 (congrArg F (funext fun t => funext fun j => (hp (j+1)).2 j (by omega) t))

end ZeroSeminorm.Polar
