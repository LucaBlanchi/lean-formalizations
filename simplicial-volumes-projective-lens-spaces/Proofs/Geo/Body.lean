module

public import Proofs.Geo.Basic

/-! The standard simplex as a cone on the opposite facet. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

set_option linter.deprecated false in
theorem body_space (m : ℕ) :
    ContractibleSpace (Body (m+1)) ∧ CompactSpace (Body (m+1)) ∧ LocallyPathConnectedSpace (Body (m+1)) := by
  let e := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m+1))).toHomeomorph
  have he : Set.range (fun t : Body (m+1) => (t.weights : Fin (m+1) → ℝ)) =
      stdSimplex ℝ (Fin (m+1)) := by
    rw [StdSimplex.range_toFun_comp_weights, stdSimplex_eq_inter]
  have hc : Convex ℝ (Set.range (fun t : Body (m+1) => (t.weights : Fin (m+1) → ℝ))) := by
    rw [he]; exact convex_stdSimplex _ _
  have hn : (Set.range (fun t : Body (m+1) => (t.weights : Fin (m+1) → ℝ))).Nonempty :=
    Set.range_nonempty _
  have : CompactSpace (Set.range (fun t : Body (m+1) => (t.weights : Fin (m+1) → ℝ))) := by
    rw [he]; infer_instance
  have := hc.locallyPathConnectedSpace
  have := hc.contractibleSpace hn
  exact ⟨e.contractibleSpace, e.symm.compactSpace, e.symm.locallyPathConnectedSpace⟩

theorem contract (m : ℕ) : ContractibleSpace (Body (m+1)) := (body_space _).1
theorem compact (m : ℕ) : CompactSpace (Body (m+1)) := (body_space _).2.1


def make (v : Fin m → ℝ) (p : ∀ i, 0 ≤ v i) (e : ∑ i, v i = 1) : Body m where
  weights := Finsupp.equivFunOnFinite.symm v
  nonneg i := by simpa using p i
  total := by simpa [Finsupp.sum_fintype] using e

@[simp] lemma make_val (v : Fin m → ℝ) (p : ∀ i, 0 ≤ v i) (e : ∑ i, v i = 1) (i) :
    (make v p e).weights i = v i := by simp [make]

lemma make_cont {f : X → Body m} (h : ∀ i, Continuous fun x => (f x).weights i) :
    Continuous f := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  exact continuous_pi h

def join (t : I) (x : Body m) : Body (m+1) :=
  make (Fin.cases t.val fun i => (1-t.val)*x.weights i)
    (by intro i;cases i using Fin.cases
        · exact t.property.1
        · simp only [Fin.cases_succ];exact mul_nonneg (sub_nonneg.mpr t.property.2) (by simp))
    (by rw [Fin.sum_univ_succ];simp [←mul_sum])

@[simp] lemma join_head (t : I) (x : Body m) : (join t x).weights 0 = t.val := by simp [join]

@[simp] lemma join_tail (t : I) (x : Body m) (i : Fin m) :
    (join t x).weights i.succ = (1-t.val)*x.weights i := by simp [join]

lemma join_cont (m : ℕ) : Continuous (Function.uncurry (join (m:=m))) := by
  apply make_cont
  intro i
  cases i using Fin.cases
  · simp only [Function.uncurry,join_head];fun_prop
  · simp only [Function.uncurry,join_tail];fun_prop

lemma join_det {t s : I} {x y : Body m} (e : join t x = join s y) :
    t = s ∧ (t=1 ∨ x=y) := by
  have eq : t = s := Subtype.ext (by rw [←join_head t x,e,join_head])
  subst s
  refine ⟨rfl,or_iff_not_imp_left.mpr fun h => ?_⟩
  have ne : 1-t.val ≠ 0 := sub_ne_zero.mpr fun q => h (Subtype.ext q.symm)
  ext i
  exact mul_left_cancel₀ ne (by rw [←join_tail,←join_tail,e])

lemma join_surj (m : ℕ) [NeZero m] : Function.Surjective (Function.uncurry (join (m:=m))) := by
  intro x
  have e := x.total_of_fintype
  rw [Fin.sum_univ_succ] at e
  have p : 0 ≤ ∑ i : Fin m, x.weights i.succ :=
    sum_nonneg fun _ _ => by simp
  let t : I := ⟨x.weights 0,by exact ⟨by simp,by linarith⟩⟩
  by_cases h : x.weights 0 = 1
  · refine ⟨(1,StdSimplex.single 0),?_⟩
    ext i
    dsimp only [Function.uncurry]
    cases i using Fin.cases with
    | zero => simp [h]
    | succ i =>
      have u := single_le_sum (s:=univ) (f:=fun i : Fin m => x.weights i.succ)
        (fun _ _ => by simp) (mem_univ i)
      have := x.weights_nonneg i.succ
      simp;linarith
  have q : 0 < 1-x.weights 0 := by have := lt_of_le_of_ne t.property.2 h;dsimp [t] at *;linarith
  let y : Body m := make (fun i => x.weights i.succ / (1-x.weights 0))
    (fun _ => div_nonneg (by simp) q.le)
    (by simp only [div_eq_mul_inv,←sum_mul];rw [←div_eq_mul_inv,div_eq_iff q.ne'];linarith)
  refine ⟨(t,y),?_⟩
  ext i
  dsimp only [Function.uncurry]
  cases i using Fin.cases with
  | zero => simp [t]
  | succ i => simp [y,t,mul_div_cancel₀ _ q.ne']

lemma join_quotient (m : ℕ) [NeZero m] : Topology.IsQuotientMap (Function.uncurry (join (m:=m))) := by
  have : CompactSpace (Body m) := by
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k => exact compact k
  have h := join_cont m
  have : T2Space (Body (m+1)) := (StdSimplex.isEmbedding_toFun_comp_weights _ _).t2Space
  exact h.isClosedMap.isQuotientMap h (join_surj m)

end CyclicBar.Geo
