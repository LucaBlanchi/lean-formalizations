module

public import Proofs.DegreeOne

@[expose] public section
open Convexity
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n p q : ℕ}

abbrev paired (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  product (singular X) (singular Y)

def together (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    C (paired X Y) n →ₗ[ℝ] C (singular (X × Y)) n :=
  Chain.bind (fun z => basis (z.1.prodMk z.2))

def apart (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    C (singular (X × Y)) n →ₗ[ℝ] C (paired X Y) n :=
  Chain.bind (fun z => basis (ContinuousMap.fst.comp z,ContinuousMap.snd.comp z))

theorem apart_together (z : C (paired X Y) n) :
    apart X Y n (together X Y n z) = z := by
  have eq : (apart X Y n).comp (together X Y n) = LinearMap.id := by
    refine lin_ext ?_
    intro x
    rw [LinearMap.comp_apply,apart,together,bind_basis,bind_basis]
    rfl
  exact DFunLike.congr_fun eq z

theorem bd_apart (z : C (singular (X × Y)) (n+1)) :
    apart X Y n (bd (singular (X × Y)) n z) =
    bd (paired X Y) n (apart X Y (n+1) z) := by
  have eq : (apart X Y n).comp (bd (singular (X × Y)) n) =
      (bd (paired X Y) n).comp (apart X Y (n+1)) := by
    refine lin_ext ?_
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,apart,apart,bind_basis,bd_basis,bd_basis,map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,bind_basis]; rfl
  exact DFunLike.congr_fun eq z

theorem bd_together (z : C (paired X Y) (n+1)) :
    together X Y n (bd (paired X Y) n z) =
    bd (singular (X × Y)) n (together X Y (n+1) z) := by
  have eq : (together X Y n).comp (bd (paired X Y) n) =
      (bd (singular (X × Y)) n).comp (together X Y (n+1)) := by
    refine lin_ext ?_
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,together,together,bind_basis,bd_basis,bd_basis,map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,bind_basis]; rfl
  exact DFunLike.congr_fun eq z

theorem compare_volume (z : C (paired X Y) n) :
    volume (paired X Y) n z ≤ volume (singular (X × Y)) n (together X Y n z) := by
  obtain ⟨h,hc,hb,he⟩ := norming z
  have c : Closed (h.comp (apart X Y n)) := by
    intro w
    rw [LinearMap.comp_apply,bd_apart]
    exact hc _
  have b : BoundedBy (h.comp (apart X Y n)) 1 := by
    intro w
    rw [LinearMap.comp_apply,apart,bind_basis]
    exact hb _
  have k := dual_estimate (together X Y n z) _ c zero_lt_one b
  rw [LinearMap.comp_apply,apart_together,one_mul,he] at k
  exact (le_abs_self _).trans k

def shuffle (x : C (singular X) (p+1)) (y : C (singular Y) (q+1)) :=
  together X Y (p+q+1) (cross (singular X) (singular Y) p q x y)

theorem shuffle_cycle (h : 0 < p+q) (x : C (singular X) (p+1)) (y : C (singular Y) (q+1))
    (hx : bd (singular X) p x = 0) (hy : bd (singular Y) q y = 0) :
    bd (singular (X × Y)) (p+q) (shuffle x y) = 0 := by
  rw [shuffle,← bd_together,cross_cycle h x y hx hy,map_zero]

theorem lower (hp : 0 < p) (hq : 0 < q)
    (x : C (singular X) (p+1)) (y : C (singular Y) (q+1))
    (hx : bd (singular X) p x = 0) (hy : bd (singular Y) q y = 0) :
    (if p = 2 ∧ q = 2 then 3 / 2 else 5 / 3) * volume (singular X) (p+1) x *
      volume (singular Y) (q+1) y ≤ volume (singular (X × Y)) (p+q+1) (shuffle x y) := by
  by_cases a : p = 1
  · subst p
    rw [degree_one x hx,mul_zero,zero_mul]; exact norm_nonneg _
  by_cases b : q = 1
  · subst q
    rw [degree_one y hy,mul_zero]; exact norm_nonneg _
  exact (product_bound (by omega) (by omega) x y hx hy).trans (compare_volume _)

end
end ProductVolume.Singular
