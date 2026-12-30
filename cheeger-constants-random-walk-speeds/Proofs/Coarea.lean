module

public import Proofs.Reiter

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Finset

variable {α G : Type} [Group G]

def loss (s : G) (E : Finset G) (p : G → ℝ) :=
  ∑ x ∈ E, max (p x - p (s*x)) 0

/-- Finite coarea formula in the direction needed below. Peel the smallest
layer off the entire support, then omit one point where the remainder
vanishes. No countability assumptions on G enter. -/
theorem coarea {S : Finset G} {h : ℝ} (low : ∀ F, h * F.card ≤ cost S F)
    (E : Finset G) (p : G → ℝ) (pos : ∀ x, 0 ≤ p x) (off : ∀ x ∉ E, p x = 0) :
    h * (∑ x ∈ E, p x) ≤ ∑ s ∈ S, loss s E p := by
  induction E using Finset.strongInductionOn generalizing p with
  | _ E ih =>
    rcases eq_empty_or_nonempty E with rfl|ne
    · simp [loss]
    obtain ⟨y,hy,le⟩ := E.exists_min_image p ne
    let q (x) := p x - if x ∈ E then p y else 0
    have qpos (x) : 0 ≤ q x := by
      by_cases e : x ∈ E
      · exact sub_nonneg.mpr (by rw [ite_eq_left e]; exact le _ e)
      simp [q,e,pos]
    have qoff (x) (hx : x ∉ E.erase y) : q x = 0 := by
      by_cases e : x = y
      · subst x; simp [q,hy]
      have h : x ∉ E := fun g => hx (mem_erase.mpr ⟨e,g⟩)
      simp [q,h,off _ h]
    have strip (x) (hx : x ∈ E) : p x = q x + p y := by simp [q,hx]
    have vanish : q y = 0 := by simp [q,hy]
    have mass : (∑ x ∈ E, p x) = (∑ x ∈ E.erase y, q x) + E.card*p y := by
      rw [sum_congr rfl strip,sum_add_distrib,sum_const,nsmul_eq_mul,
        ← add_sum_erase E q hy,vanish,zero_add]
    have edge (s : G) : loss s E p = loss s (E.erase y) q + outside s E*p y := by
      have ex (x) (hx : x ∈ E) : max (p x-p (s*x)) 0 =
          max (q x-q (s*x)) 0 + if s*x ∉ E then p y else 0 := by
        by_cases e : s*x ∈ E
        · rw [strip _ hx,strip _ e,add_sub_add_right_eq_sub,ite_eq_right (not_not.mpr e),add_zero]
        rw [off _ e,qoff _ (mt mem_of_mem_erase e),sub_zero,sub_zero,max_eq_left (pos _),
          max_eq_left (qpos _),ite_eq_left e,strip _ hx]
      have atY : max (q y-q (s*y)) 0 = 0 := by
        rw [vanish,max_eq_right (sub_nonpos.mpr (qpos _))]
      rw [loss,sum_congr rfl ex,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
        ← add_sum_erase E (fun x => max (q x-q (s*x)) 0) hy,atY,zero_add]
      rfl
    have r := ih _ (erase_ssubset hy) q qpos qoff
    simp only [edge,sum_add_distrib,← sum_mul,mass]
    unfold cost at *
    linarith [mul_le_mul_of_nonneg_right (low E) (pos y)]

namespace Trial
def mass (t : Trial α) (a : α) := t.avg fun b => if b = a then (1:ℝ) else 0

variable (t : Trial α)
lemma mass_nonneg (x : α) : 0 ≤ t.mass x :=
  (t.all_of_forall (fun _ => True.intro)).lower (fun _ _ => by split <;> norm_num)

variable {t} {E : Finset α}
lemma All.off (h : t.All (fun a => a ∈ E)) (x : α) (hx : x ∉ E) : t.mass x = 0 := by
  refine (h.congr (g := fun _ => 0) ?_).trans (avg_const ..)
  intro a ha
  exact ite_eq_right (fun e : a = x => hx (e ▸ ha))

lemma All.sum_mass (h : t.All (fun a => a ∈ E)) (f : α → ℝ) :
    (∑ x ∈ E, t.mass x * f x) = t.avg f := by
  simp only [mass,← avg_mul',← avg_sum]
  exact h.congr (fun a ha => by simp [ite_mul,ha])

lemma All.prob (h : t.All (fun a => a ∈ E)) : (∑ x ∈ E, t.mass x) = 1 := by
  simpa using h.sum_mass (fun _ => 1)

end Trial

variable {S : Finset G}
lemma Reiter.bound (a : Reiter G) (S : Finset G) (ε : ℝ) (he : 0 < ε) :
    ∃ (t : Trial G) (E : Finset G), t.All (fun x => x ∈ E) ∧ ∀ s ∈ S, loss s E t.mass ≤ ε := by
  obtain ⟨t,ht⟩ := a S ε he
  obtain ⟨E,hE⟩ := t.finite
  refine ⟨t,E,hE,fun s hs => ?_⟩
  let A := E.filter fun x => t.mass (s*x) < t.mass x
  let f (z : G) : ℝ := if s⁻¹*z ∈ A then 1 else 0
  have hf (z) : f z ∈ Set.Icc (0:ℝ) 1 := by unfold f; split <;> norm_num
  have h := ht s hs f hf
  have e : t.avg (fun x => f (s*x)) = ∑ x ∈ A, t.mass x := by
    rw [← hE.sum_mass]
    simp only [f,inv_mul_cancel_left,mul_ite,mul_one,mul_zero,← sum_filter]
    rw [filter_mem_eq_inter,inter_eq_right.mpr (filter_subset ..)]
  have j : t.avg f = ∑ x ∈ A, t.mass (s*x) := by
    let B := A.image (fun x => s*x)
    have hB : t.All (fun x => x ∈ E ∪ B) := hE.imp (fun _ h => mem_union_left _ h)
    have eq (z) : f z = if z ∈ B then 1 else 0 := by
      have iff : z ∈ B ↔ s⁻¹*z ∈ A := by
        simp only [B,mem_image,← eq_inv_mul_iff_mul_eq]; simp
      simp only [f,iff]
    rw [← hB.sum_mass]
    simp only [eq,mul_ite,mul_one,mul_zero,← sum_filter]
    rw [filter_mem_eq_inter,inter_eq_right.mpr subset_union_right]
    exact sum_image (mul_right_injective s).injOn
  have id (x) : max (t.mass x-t.mass (s*x)) 0 =
      if t.mass (s*x) < t.mass x then t.mass x-t.mass (s*x) else 0 := by
    split
    next q => exact max_eq_left (sub_nonneg.mpr q.le)
    next q => exact max_eq_right (sub_nonpos.mpr (not_lt.mp q))
  simp only [loss,id,← sum_filter,sum_sub_distrib]
  rw [e,j] at h
  exact sub_le_iff_le_add'.mpr h

lemma Reiter.zero (a : Reiter G) (S : Finset G) : Sharp S 0 := by
  constructor
  · intro F; rw [zero_mul]; exact sum_nonneg fun _ _ => by unfold outside; positivity
  intro ε he
  rw [zero_add]
  by_contra! contra
  have low (F : Finset G) : ε*F.card ≤ cost S F := by
    rcases eq_empty_or_nonempty F with rfl|h
    · simp [cost,outside]
    exact (contra _ h).le
  obtain ⟨t,E,hE,h⟩ := a.bound S (ε/(S.card+1:ℝ)) (by positivity)
  have bd := (coarea low E t.mass t.mass_nonneg hE.off).trans (sum_le_sum h)
  rw [hE.prob,mul_one,sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ (by positivity)] at bd
  linarith

end Cheeger.Speed
