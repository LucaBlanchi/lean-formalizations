module

public import Proofs.Geo.Parity

/-! The torsion profile of all representatives of a fundamental class. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

variable {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ}
    {z : Chains ℤ_[p] X m} {c : Chains ℚ_[p] X m} {a : c.support → ℤ}

def ProfileIneq (a : I → ℤ) (b : ℕ) (T : J → ℕ) (h : ℕ) :=
  ∀ l : ℕ, l * b + ∑ i, min l (T i - h) ≤ ∑ j, cutoff l (a j)

lemma profile (u : Oriented A z) (v : Reading p X m B r t) (ε : ℕ)
    (w : Represents A z c) (q : Costs p c a) (g : ∀ i, a i ≤ h) :
    ProfileIneq a (freeCount B m ε) (exponents r t m ε) h := by
  intro l
  by_cases y : l = 0
  · simp [y]
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  obtain ⟨x,e⟩ := integral_chain p h c (fun i => by
    rw [q i,←zpow_natCast];exact zpow_le_zpow_right₀ hp (g i))
  have b : change (embed p) x - (p:ℚ_[p])^h • change (embed p) z ∈ relations ℚ_[p] A m := by
    rw [embed,e,←smul_sub]
    exact Submodule.smul_mem _ _ w
  let f := PadicInt.toZModPow (p:=p) (h+l)
  let c' := change f x
  have sub : c'.support ⊆ c.support := by
    intro i hi
    by_contra e'
    apply Finsupp.mem_support_iff.mp hi
    have d := DFunLike.congr_fun e i
    rw [Finsupp.smul_apply,Finsupp.notMem_support_iff.mp e',smul_zero] at d
    have r : x i = 0 := PadicInt.coe_eq_zero.mp d
    simp [c',r]
  let j (i : c'.support) : c.support := ⟨_,sub i.property⟩
  have inj : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun x : c.support => x.val) h)
  let n (i : c'.support) := cutoff l (a (j i))
  have kill (i : c'.support) : c' i * (p:Mod p (h+l))^(n i) = 0 :=
    exact_cutoff _ _ _ (DFunLike.congr_fun e i.val) (q (j i)) l
  apply (reading_bound u v x b l ε (Nat.pos_of_ne_zero y) n kill).trans
  have t := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image j))
    (f:=fun i => cutoff l (a i)) (fun _ _ _ => Nat.zero_le _)
  rwa [sum_image inj.injOn] at t

end Profile

end CapVolume
