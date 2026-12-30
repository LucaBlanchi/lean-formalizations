module
public import Proofs.Probe
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PGroup
public import Proofs.Triangular
@[expose] public noncomputable section
namespace WordTests.Reconstruct
open Function
open scoped Classical commutatorElement

variable {G H U : Type} [Group G] [Group H] [Group U] [Finite G] [Finite H] [Finite U]

def fraction (D : Subgroup U) (f : U →* G) : ℝ := 1 / Nat.card (D.map f)

theorem moment (D : Subgroup U) (f : U →* G) (d : ℕ) :
    fraction D f ^ d = avg (fun z : Fin d → D => δ (lift d (f.comp D.subtype) z)) := by
  let m := f.comp D.subtype
  have ht (z : Fin d → D) :
      δ (lift d m z) = δ (lift d m.rangeRestrict z) := by
    exact δ_map (π := lift d m.range.subtype)
      (fun a b e => funext fun i => Subtype.ext (congrFun e i)) (lift d m.rangeRestrict z)
  rw [avg_congr ht, uniform _ (lift_onto m.rangeRestrict_surjective d) δ, avg_δ,
    Nat.card_fun, Nat.card_fin, Nat.cast_pow]
  simp [fraction, m, MonoidHom.range_comp]

variable {r s : ℕ}
theorem restrict_test (j : FreeGroup (Fin s) →* U)
    (g : (Fin s → G) → U →* G) (hg : ∀ x, (g x).comp j = FreeGroup.lift x)
    (h : (Fin s → H) → U →* H) (hh : ∀ x, (h x).comp j = FreeGroup.lift x)
    (test : ∀ w : Words s r, (∀ i, w i ∈ commutator (FreeGroup (Fin s))) →
      prob G w = prob H w)
    (D : Subgroup U) (le : D ≤ (commutator (FreeGroup (Fin s))).map j)
    (d : ℕ) (hd : d ≤ r) :
    avg (fun x => fraction D (g x) ^ d) = avg (fun y => fraction D (h y) ^ d) := by
  simp_rw [moment]
  rw [avg_comm, avg_comm (fun y (z : Fin d → D) => δ (lift d ((h y).comp D.subtype) z))]
  apply avg_congr
  intro z
  choose v hv he using fun i => Subgroup.mem_map.mp (le (z i).2)
  let w : Words s r := fun i => if hi : i.val < d then v ⟨i.val, hi⟩ else 1
  have aux {A : Type} [Group A] (a : U →* A) :
      δ (lift d (a.comp D.subtype) z) = δ (lift r (a.comp j) w) := by
    have eq : lift d (a.comp D.subtype) z = 1 ↔ lift r (a.comp j) w = 1 := by
      change (fun i => a (z i)) = (1 : Fin d → A) ↔
        (fun i => a (j (w i))) = (1 : Fin r → A)
      constructor
      · intro e
        funext i
        by_cases hi : i.val < d
        · simpa [w,hi,he] using congrFun e ⟨i.val,hi⟩
        · simp [w,hi]
      · intro e
        funext i
        simpa [w,i.isLt,he] using congrFun e ⟨i.val,lt_of_lt_of_le i.isLt hd⟩
    unfold δ
    split <;> split <;> aesop
  simp_rw [aux,hg,hh]
  apply test w
  intro i
  unfold w
  split
  · apply hv
  · exact Subgroup.one_mem _

end WordTests.Reconstruct
