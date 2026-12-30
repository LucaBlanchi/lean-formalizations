module

public import Proofs.Square

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset

variable {α G : Type} [Group G]

def Trial.energy (t : Trial α) : ℝ := t.avg t.mass

lemma Trial.energy_nonneg (t : Trial α) : 0 ≤ t.energy :=
  (t.all_of_forall (fun _ => True.intro)).lower fun _ _ => t.mass_nonneg _

lemma Trial.All.squares {t : Trial α} {E : Finset α} (e : t.All (fun x => x ∈ E)) :
    (∑ x ∈ E, (t.mass x)^2) = t.energy := by
  simp only [pow_two,energy,e.sum_mass t.mass]

lemma Trial.mass_sq (t : Trial α) (x : α) : (t.mass x)^2 ≤ t.energy := by
  obtain ⟨E,e⟩ := t.finite
  by_cases h : x ∈ E
  · rw [← e.squares]
    exact single_le_sum (f := fun y => t.mass y ^ 2) (fun _ _ => sq_nonneg _) h
  rw [e.off x h]
  simpa using t.energy_nonneg

lemma Trial.shifted (t : Trial G) (s : G) (E : Finset G) :
    (∑ x ∈ E, t.mass (s*x)^2) ≤ t.energy := by
  obtain ⟨F,e⟩ := t.finite
  have m : t.All (fun x => x ∈ F ∪ E.image (fun x => s*x)) :=
    e.imp (fun _ h => mem_union_left _ h)
  rw [← m.squares]
  have h := sum_le_sum_of_subset_of_nonneg
    (f := fun x => t.mass x ^ 2) (subset_union_right (s₁ := F) (s₂ := E.image (fun x => s*x)))
    (fun _ _ _ => sq_nonneg _)
  rw [sum_image (mul_right_injective s).injOn] at h
  exact h

lemma Trial.cross (p q : Trial G) (s : G) :
    p.avg (fun x => q.mass (s*x)) = q.avg (fun y => p.mass (s⁻¹*y)) := by
  unfold mass
  rw [Trial.interchange]
  exact Trial.congr _ fun y => Trial.congr _ fun x => by
    have e : y = s*x ↔ x = s⁻¹*y := by rw [eq_inv_mul_iff_mul_eq,eq_comm]
    simp only [e]

variable {p q : Trial G} {A : Finset G} {E : Finset G}

def evolves (A : Finset G) (p q : Trial G) :=
  ∀ x, (∑ s ∈ A, p.mass (s*x)) = A.card*q.mass x

lemma evolves.cross (step : evolves A p q) :
    (∑ s ∈ A, q.avg (fun x => p.mass (s*x))) = A.card*q.energy := by
  rw [← Trial.avg_sum]
  unfold evolves at step
  simp only [step,Trial.avg_mul,Trial.energy]

lemma cross_sq (p q : Trial G) (ep : p.All (fun x => x ∈ E)) (s : G) :
    (∑ x ∈ E, (p.mass x - q.mass (s*x))^2) ≤
      p.energy + q.energy - 2*p.avg (fun x => q.mass (s*x)) := by
  have e (x) : (p.mass x - q.mass (s*x))^2 =
      p.mass x^2 + q.mass (s*x)^2 - 2*(p.mass x*q.mass (s*x)) := by ring
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,ep.squares,
    ep.sum_mass (fun x => q.mass (s*x))]
  exact sub_le_sub_right (add_le_add le_rfl (q.shifted s E)) _

lemma jumps (sym : ∀ s ∈ A, s⁻¹ ∈ A) (step : evolves A p q)
    (ep : p.All (fun x => x ∈ E)) (eq : q.All (fun x => x ∈ E)) :
    (∑ s ∈ A, ∑ x ∈ E, ((p.mass x - q.mass (s*x))^2 + (q.mass x - p.mass (s*x))^2)) ≤
      2*A.card*(p.energy-q.energy) := by
  simp only [sum_add_distrib]
  refine (add_le_add (sum_le_sum (fun s (_ : s ∈ A) => cross_sq p q ep s))
    (sum_le_sum (fun s (_ : s ∈ A) => cross_sq q p eq s))).trans_eq ?_
  have rev : (∑ s ∈ A, p.avg (fun x => q.mass (s*x))) = A.card*q.energy := by
    simp only [Trial.cross p q]
    rw [sum_inverse sym (fun s => q.avg (fun x => p.mass (s*x))),step.cross]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,rev,step.cross]
  ring

lemma edge_energy {δ : ℝ} (hd : 0 < δ) (a b c d : ℝ) :
    δ * max ((a^2+b^2) - (c^2+d^2)) 0 ≤
      δ^2*(a^2+b^2) + ((a-d)^2+(b-c)^2) := by
  rcases le_total (a^2+b^2-(c^2+d^2)) 0 with l|l
  · rw [max_eq_right l,mul_zero]; positivity
  rw [max_eq_left l]
  nlinarith [sq_nonneg (δ*a-(a-d)),sq_nonneg (δ*b-(b-c)),
    mul_nonneg hd.le (sq_nonneg (a-d)),mul_nonneg hd.le (sq_nonneg (b-c))]

theorem contraction (sym : ∀ s ∈ A, s⁻¹ ∈ A) (step : evolves A p q)
    (d : 0 < A.card) {c : ℝ} (hc : 0 < c)
    (low : ∀ E, (A.card*c)*E.card ≤ cost A E) :
    q.energy ≤ (1-c^2/8)*p.energy := by
  obtain ⟨P,hP⟩ := p.finite
  obtain ⟨Q,hQ⟩ := q.finite
  let E := P ∪ Q
  have ep : p.All (fun x => x ∈ E) := hP.imp (fun _ h => mem_union_left _ h)
  have eq : q.All (fun x => x ∈ E) := hQ.imp (fun _ h => mem_union_right _ h)
  let f (x) := p.mass x^2 + q.mass x^2
  have mass : (∑ x ∈ E, f x) = p.energy + q.energy := by
    simp only [f,sum_add_distrib,ep.squares,eq.squares]
  have h := coarea low E f (fun _ => by unfold f; positivity)
    (fun x hx => by simp [f,ep.off _ hx,eq.off _ hx])
  have e (s : G) : c/2 * loss s E f ≤
      (c/2)^2*(∑ x ∈ E, f x) +
        ∑ x ∈ E, ((p.mass x-q.mass (s*x))^2 + (q.mass x-p.mass (s*x))^2) := by
    rw [loss,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ => edge_energy (by positivity) _ _ _ _
  have bound := sum_le_sum (fun s (_ : s ∈ A) => e s)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,mass] at bound
  rw [mass] at h
  have j := jumps sym step ep eq
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr d : (0:ℝ) < A.card)
  have non : 0 ≤ (A.card:ℝ)*c^2*q.energy :=
    mul_nonneg (by positivity) q.energy_nonneg
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c/2)]

end Cheeger.Speed
