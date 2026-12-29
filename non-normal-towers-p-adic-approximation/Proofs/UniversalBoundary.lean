module

public import Proofs.CyclicBasis

/-! The transpose of the actual integral coboundary detects every
nonzero finitely supported chain on the universal cover. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Monoid Mapping

variable {A : ℕ} {Y : Type}

def gradient (α : Motion (Bg A) Y) (v : Y → ℤ) :=
  (fun y => v (α (x A) y) - v y, fun y => v (α (t A) y) - v y)

theorem cellular_chain_proof (α : Motion (Bg A) Y) (v : Y → ℤ) :
    differential α (gradient α v) = 0 := by
  funext y
  have tel : (∑ j ∈ Finset.range A, (v (α (x A) (α (x A^j) y)) - v (α (x A^j) y))) =
      v (α (x A^A) y) - v y := by
    simp_rw [←Equiv.Perm.mul_apply,←map_mul,←pow_succ']
    simpa using Finset.sum_range_sub (fun n => v (α (x A^n) y)) A
  simp only [differential,gradient,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.zero_apply,tel]
  rw [←Equiv.Perm.mul_apply,←map_mul,←Equiv.Perm.mul_apply,←map_mul,←mul_assoc,
    rel,mul_inv_cancel_right,←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel,map_one,Equiv.Perm.one_apply]
  ring

lemma vertical_edge (α : Motion (Bg A) Y) (u y : Y) :
    differential α (0,Pi.single (α (x A*(t A)⁻¹) u) 1) y =
      (Pi.single u (1:ℤ) : Y → ℤ) y - (Pi.single (α (x A^A) u) (1:ℤ) : Y → ℤ) y := by
  simp only [differential,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.zero_apply,
    zero_add,Finset.sum_const_zero,sub_zero]
  rw [move_single,move_single,inv_inv,← Equiv.Perm.mul_apply, ← map_mul,inv_mul_cancel,
    map_one,Equiv.Perm.one_apply,← Equiv.Perm.mul_apply,← map_mul,← mul_assoc,rel,
    mul_inv_cancel_right]

lemma paired_single (c : Y →₀ ℤ) (g : Y) :
    (∑ y ∈ c.support, c y * (Pi.single g (1:ℤ) : Y → ℤ) y) = c g := by
  rw [Finset.sum_eq_single g]
  · simp
  · intro y _ h; simp [h]
  · intro h; simp [Finsupp.notMem_support_iff.mp h]

def universalSheet (p : ℕ) (i : Roles p) : Motion (Bg (magnitude p i)) (GroupAt p) :=
  (Cells.regular (GroupAt p)).comp (CoprodI.of (M:=Factors p) (i:=i))

theorem boundary_proof (p : ℕ) [Fact p.Prime] (c : ∀ _i : Roles p, GroupAt p →₀ ℤ)
    (cycle : ∀ i e, ∑ y ∈ (c i).support,
      c i y * differential (A:=magnitude p i) (universalSheet p i) e y = 0) : c = 0 := by
  let : DecidableEq (GroupAt p) := fun _ _ => Classical.propDecidable _
  let a := fun i y => c i y
  have z : a = 0 := by
    apply acyclic_proof p
    · intro i
      exact (c i).support.finite_toSet.subset fun x h => Finsupp.mem_support_iff.mpr h
    · intro i g
      let α := universalSheet p i
      let D := magnitude p i
      have h := cycle i (0,Pi.single (α (x D*(t D)⁻¹) g) 1)
      change ∑ y ∈ (c i).support, c i y *
        differential (A:=D) α (0,Pi.single (α (x D*(t D)⁻¹) g) 1) y = 0 at h
      simp_rw [vertical_edge (A:=D) α g,mul_sub] at h
      rw [Finset.sum_sub_distrib,paired_single,paired_single,sub_eq_zero] at h
      have he : α (x D^D) g = stepCircle p i*g := by
        change CoprodI.of (M:=Factors p) (i:=i) (x D^D) * g = _
        rw [map_pow];rfl
      rw [he] at h
      exact sub_eq_zero.mpr h.symm
  funext i
  exact Finsupp.ext (fun y => congrFun (congrFun z i) y)

end NonNormalTower
