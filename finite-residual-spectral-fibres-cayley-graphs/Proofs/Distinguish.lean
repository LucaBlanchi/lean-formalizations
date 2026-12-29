module
public import Proofs.Kernels
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset

open Area
namespace Detector
variable {r s : Bits}

def probe (r : Bits) (n : ℕ) := X^(m n) * Y^(m n*u r (slot n))

theorem distinguish (h : r ≠ s) : ∃ w ∈ kernel r, w ∉ kernel s ∧ w ∈ D₂ := by
  obtain ⟨n,hne⟩ := split (Ne.symm h)
  have hi : i (probe s n) = m n := by simp [probe]
  have hj : j (probe s n) = m n*u s (slot n) := by simp [probe]
  have hs : readZ s n (test (probe s n)) ≠ 0 := by rw [probed s n _ hi hj];decide
  refine ⟨test (probe s n),⟨test_mem _,fun k => ?_⟩,fun hk => hs (hk.2 n),test_mem _⟩
  by_contra g
  have he := layer_eq (active_of_read g) (active_of_read hs)
  subst k
  exact g (other hne _ hi hj)

theorem injective : Function.Injective kernel := by
  intro r s e
  by_contra h
  obtain ⟨w,hw,bad,_⟩ := distinguish h
  exact bad (e ▸ hw)

theorem nonzero (r : Bits) : derivedSeries (Model r) 2 ≠ ⊥ := by
  let s : Bits := fun i => !(r i)
  have diff : s ≠ r := fun e => by have h := congrFun e 0; simp [s] at h
  obtain ⟨w,_,hn,hw⟩ := distinguish diff
  intro he
  have h : q r w ∈ derivedSeries (Model r) 2 := map_derivedSeries_le_derivedSeries (q r) 2 ⟨w,hw,rfl⟩
  rw [he,Subgroup.mem_bot] at h
  exact hn ((QuotientGroup.eq_one_iff _).mp h)
end Detector
end FiniteResidual
