module
public import Proofs.Paired.Linear
public import Proofs.Paired.Closed
@[expose] public noncomputable section
namespace ProductVolume.Singular.Paired
open Function
open scoped Classical

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}

def tests (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (p q : ℕ) (D : ℝ) : Prop :=
  ∀ (m l : ℕ) (x : C (singular X) (p+1)) (y : C (singular Y) (q+1)),
    glued (singular X) p m x → glued (singular Y) q l y →
    volume (singular (X × Y)) (p+q+1) (shuffle x y) ≤ D * m * l

lemma of_tests {D : ℝ} (hd : 0 ≤ D) (h : 0 < p+q) (ht : tests X Y p q D)
    (a : Hom X p) (b : Hom Y q) : ‖times h a b‖ ≤ D * ‖a‖ * ‖b‖ := by
  refine upper_inf (by positivity) b ?_
  intro y hy hb
  rw [mul_right_comm]
  refine upper_inf (by positivity) a ?_
  intro x hx ha
  rw [← ha,← hb,times_cl]
  let L := productMap X Y p q
  refine transfer (L.flip y) (D * ‖y‖) ?_ x hx
  intro m u hu _
  rw [mul_right_comm]
  exact transfer (L u) (D * m) (fun l v hv _ => ht m l u v hu hv) y hy

lemma cost {K : Family} {n m : ℕ} {x : C K (n+1)} (g : glued K n m x) :
    volume K (n+1) x ≤ m := by
  exact (Submodule.Quotient.norm_mk_le _ x).trans (glued_norm g)

theorem criterion {D : ℝ} (hd : 0 ≤ D) (h : 0 < p+q) :
    tests X Y p q D ↔
    ∀ (x : C (singular X) (p+1)) (y : C (singular Y) (q+1)),
      bd (singular X) p x = 0 → bd (singular Y) q y = 0 →
      volume (singular (X × Y)) (p+q+1) (shuffle x y) ≤
        D * volume (singular X) (p+1) x * volume (singular Y) (q+1) y := by
  constructor
  · intro ht x y hx hy
    have H := of_tests hd h ht (cl x hx) (cl y hy)
    rw [times_cl] at H
    exact H
  · intro ht m l x y hx hy
    refine (ht x y (glued_closed hx) (glued_closed hy)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (cost hx) hd) (cost hy)
      (norm_nonneg _) (by positivity)

end ProductVolume.Singular.Paired
