module

public import Proofs.Torsion
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public noncomputable section

namespace PadicBetti.Power.Congruence

open Matrix

variable {p : ℕ} [hp : Fact p.Prime]

lemma unipotents (b : Bool) (x : ℤ_[p]) : unitri b (x * (p:ℤ_[p])^2) ∈ closed p := by
  refine DenseRange.induction_on PadicInt.denseRange_natCast x ?_ ?_
  · have hh : Continuous (fun z : ℤ_[p] => unitri b (z*(p:ℤ_[p])^2)) := by
      apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      apply continuous_matrix
      intro i j
      cases b <;> fin_cases i <;> fin_cases j <;> simp [unitri] <;> fun_prop
    exact (base p).range.isClosed_topologicalClosure.preimage hh
  intro n
  apply Subgroup.le_topologicalClosure
  exact ⟨(FreeGroup.of b)^n,by rw [map_pow,base,free,FreeGroup.lift_apply_of,u_pow]⟩

lemma sl_eq {a b : Two ℤ_[p]} (h : a.val 0 0 ≠ 0)
    (h₁ : a.val 0 0 = b.val 0 0) (h₂ : a.val 0 1 = b.val 0 1)
    (h₃ : a.val 1 0 = b.val 1 0) : a = b := by
  have ha := a.property
  have hb := b.property
  rw [det_fin_two] at ha hb
  rw [← h₁,← h₂,← h₃] at hb
  have h₄ := mul_left_cancel₀ h (sub_left_inj.mp (ha.trans hb.symm))
  apply SpecialLinearGroup.ext
  intro i j; fin_cases i <;> fin_cases j <;> assumption

lemma lower_upper (g : Two ℤ_[p]) (x y v w : ℤ_[p]) (ha : g.val 0 0 = 1+x*y)
    (hb : g.val 0 1 = x + w * g.val 0 0)
    (hc : g.val 1 0 = y + v * g.val 0 0) (hu : g.val 0 0 ≠ 0) :
    g = unitri false v * unitri true x * unitri false y * unitri true w := by
  apply sl_eq hu
  all_goals
    simp only [SpecialLinearGroup.coe_mul,unitri]
    simp [Matrix.mul_apply,Fin.sum_univ_two,ha,hb,hc] <;> ring

lemma covers (g : Two ℤ_[p]) (h : proj p 4 g = 1) : g ∈ closed p := by
  obtain ⟨A,hA⟩ := (congruent _ _).mp h
  let m := (p:ℤ_[p])^2
  have ha : g.val 0 0 = 1 + m*(A 0 0*m) := by
    rw [hA,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply_eq]
    unfold m; ring
  have hb : g.val 0 1 = m*(A 0 1*m) := by
    rw [hA,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply_ne (by decide),zero_add]
    unfold m; ring
  have hc : g.val 1 0 = m*(A 1 0*m) := by
    rw [hA,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply_ne (by decide),zero_add]
    unfold m; ring
  have hu : IsUnit (g.val 0 0) := by
    by_contra hn
    have H := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
    rw [ha] at H
    exact PadicInt.irreducible_p.not_dvd_isUnit isUnit_one
      ((dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)).mp H)
  obtain ⟨t,ht⟩ := hu.exists_left_inv
  let v := (m*A 1 0-A 0 0)*t
  let w := (m*A 0 1-1)*t
  have H := lower_upper g m (A 0 0*m) (v*m) (w*m) ha
    (by rw [hb]; unfold w; rw [mul_right_comm _ t m,mul_assoc _ t,ht]; ring)
    (by rw [hc]; unfold v; rw [mul_right_comm _ t m,mul_assoc _ t,ht]; ring) hu.ne_zero
  rw [H]
  have h₀ : unitri true m ∈ closed p := by simpa [m] using unipotents true (1:ℤ_[p])
  exact (closed p).mul_mem ((closed p).mul_mem
    ((closed p).mul_mem (unipotents _ v) h₀) (unipotents _ _)) (unipotents _ w)

lemma open_group (p : ℕ) [Fact p.Prime] : IsOpen (closed p : Set (Two ℤ_[p])) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
  exact Filter.mem_of_superset ((locally p 4 1).mem_nhds rfl) (fun g hg =>
    covers g (Eq.trans hg (map_one _)))

end PadicBetti.Power.Congruence
