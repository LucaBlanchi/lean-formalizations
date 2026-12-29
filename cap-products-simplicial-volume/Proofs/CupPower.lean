module

public import Proofs.Cup

@[expose] public section

open scoped Simplicial
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

open CategoryTheory
universe u v
variable {X : SSet.{u}} {R : Type v} [CommRing R]

theorem front_id (x : X _⦋m⦌) : front m x = x := by
  have he : segment m m 0 = 𝟙 _ := by
    ext i
    change min (0+i.val) m = i.val
    have hi : i.val < m+1 := i.isLt
    omega
  rw [front, he, op_id, X.map_id]
  rfl

theorem shift (x : X _⦋2+k⦌) (i : ℕ) (h : i+2 ≤ k) :
    X.map (segment 2 k i).op (back k x) = X.map (segment 2 (2+k) (i+2)).op x := by
  have he : segment 2 k i ≫ segment k (2+k) (2+k-k) = segment 2 (2+k) (i+2) := by
    ext j
    have hj : j.val < 3 := j.isLt
    change min (2+k-k+min (i+j.val) k) (2+k) = min (i+2+j.val) (2+k)
    omega
  rw [back, ← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, he]

theorem power (a : cocycles R X 2) (n : ℕ) (hn : 0 < n) :
    ∃ b : cocycles R X (2*n), EvenProduct R X n b ∧
      ∀ x, b.val x = ∏ j : Fin n, a.val (X.map (segment 2 (2*n) (2*j.val)).op x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      refine ⟨a,.one a (by decide) (by decide),fun x => ?_⟩
      rw [Fin.prod_univ_succ, Fintype.prod_empty, mul_one]
      exact (congrArg a.val (front_id x)).symm
    obtain ⟨b,hb,hb'⟩ := ih (by omega)
    rw [show 2*(n+1) = 2+2*n by omega]
    obtain ⟨c,hc⟩ := cup_exists a b
    refine ⟨c,.cons a (by decide) (by decide) hb hc,fun x => ?_⟩
    rw [hc, hb', Fin.prod_univ_succ]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [shift x _ (by omega)]
    rfl

def aug (R : Type v) [CommRing R] (X : SSet.{u}) : Chains R X 0 →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ => 1)

theorem aug_rel (R : Type v) [CommRing R] (X : SSet.{u}) :
    relations R (⊥ : X.Subcomplex) 0 ≤ (aug R X).ker := by
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x,hx,_⟩; exact False.elim hx
  · rintro _ ⟨x,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, boundary]
    simp [aug,sum_range_succ]

def augQ (R : Type v) [CommRing R] (X : SSet.{u}) :
    ModBoundaries R (⊥ : X.Subcomplex) 0 →ₗ[R] R :=
  (relations R (⊥ : X.Subcomplex) 0).liftQ (aug R X) (aug_rel R X)

theorem aug_cap (a : cocycles R X m) (c : Chains R X m) :
    augQ R X (evalCap ⊥ c a 0) = Finsupp.linearCombination R a.val c := by
  rw [lc_eval]
  change augQ R X (∑ j : c.support, (c j * a.val (front m j.val)) •
    classOf R ⊥ (back 0 j.val)) = _
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, front_id]
  change (c j * a.val j.val) • aug R X (Finsupp.single (back 0 j.val) 1) = _
  rw [aug,Finsupp.linearCombination_single, one_smul, smul_eq_mul, mul_one, smul_eq_mul]

end
end CapVolume.Projective
