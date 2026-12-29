module

public import Proofs.Cochain
public import Proofs.Mean
public import Proofs.Wreath

@[expose] public section

namespace ZeroSeminorm
namespace Bar

noncomputable section

open Digits

universe u v
variable {G : Type u} [Group G] {K : Type v} [Group K] {n : ℕ}

def row (x : Fin (n+1) → Wreath G) (j : ℤ) : Fin (n+1) → G :=
  fun i => (x i).left j

def meanCo (m : Mean) (G : Type*) [Group G] (n : ℕ) :
    Co G n →ₗ[ℝ] Co (Wreath G) n where
  toFun := fun f => fromTuple (fun x : Fin (n+1) → Wreath G =>
      m.avg (fun j => f (gen (row x j)))) ‖f‖ (fun _ => m.contract _ _ (fun _ => gen_bound f _))
  map_add' := by
    intro f g
    apply Chain.ext
    intro x
    simp only [fromTuple,Chain.extend_basis,add_apply]
    exact map_add m.avg _ _
  map_smul' := by
    intro c f
    apply Chain.ext
    intro x
    simp only [fromTuple,Chain.extend_basis,smul_apply,RingHom.id_apply]
    exact map_smul m.avg c _

theorem meanCo_gen (m : Mean) (f : Co G n) (x : Fin (n+1) → Wreath G) :
    meanCo m G n f (gen x) = m.avg (fun j => f (gen (row x j))) := by
  refine fromTuple_gen (f := fun x : Fin (n+1) → Wreath G =>
    m.avg (fun j => f (gen (row x j)))) (M := ‖f‖)
    (hf := fun _ => m.contract _ _ (fun _ => gen_bound f _)) ?_ x
  intro a y
  have he (j : ℤ) : gen (row (fun i => a * y i) j) = gen (row y (j-a.right.toAdd)) :=
    gen_inv (a.left j) (row y (j-a.right.toAdd))
  simp only [he]
  exact m.invariant (fun k => f (gen (row y k))) _ (fun _ => gen_bound f _) _

theorem meanCo_norm (m : Mean) (f : Co G n) : ‖meanCo m G n f‖ ≤ ‖f‖ :=
  norm_of_gens _ (norm_nonneg _) (fun x => by
    rw [meanCo_gen]
    exact m.contract _ _ (fun _ => gen_bound _ _))

def extendWreath (m : Mean) (G : Type*) [Group G] : CochainMap G (Wreath G) where
  act := fun n => (meanCo m G n).mkContinuous 1 (fun f => by rw [one_mul]; exact meanCo_norm _ _)
  norm := fun _ f => meanCo_norm m f
  comm := by
    intro n f
    change meanCo m G (n+1) (f.comp (bd G n)) = (meanCo m G n f).comp (bd (Wreath G) n)
    apply gen_ext
    intro x
    simp only [meanCo_gen,ContinuousLinearMap.comp_apply,bd_gen,map_sum,map_smul]
    let g := fun i : Fin (n+2) => fun j : ℤ => f (gen (row x j ∘ i.succAbove))
    have h : (fun j => ∑ i : Fin (n+2), (-1:ℝ)^i.val • g i j) =
        ∑ i : Fin (n+2), (-1:ℝ)^i.val • g i := by
      funext j
      simp only [Finset.sum_apply,Pi.smul_apply]
    exact (congrArg m.avg h).trans (by rw [map_sum]; simp only [map_smul]; rfl)

theorem contract_diag (m : Mean) (f : Co G n) (x : Fin (n+1) → G) :
    (extendWreath m G).act n f (gen (diagonal G ∘ x)) = f (gen x) := by
  change meanCo m G n f (gen (diagonal G ∘ x)) = _
  rw [meanCo_gen]
  exact m.const (f (gen x))

def doubleMean (m : Mean) (G : Type*) [Group G] : CochainMap G (Wreath (Wreath G)) :=
  (extendWreath m (Wreath G)).after (extendWreath m G)

theorem double_diag (m : Mean) (f : Co G n) (x : Fin (n+1) → G) :
    (doubleMean m G).act n f (gen (diag2 G ∘ x)) = f (gen x) := by
  change (extendWreath m (Wreath G)).act n ((extendWreath m G).act n f)
    (gen (diagonal _ ∘ (diagonal G ∘ x))) = _
  rw [contract_diag,contract_diag]

/-- Every countable group embeds in a two-generator group with a contracting
cochain extension in all degrees. -/
theorem countable_extension (P : Type*) [Group P] [Countable P] :
    ∃ (φ : FTwo →* Wreath (Wreath P)) (ι : P →* φ.range) (F : CochainMap P φ.range),
      Function.Injective ι ∧
      ∀ n : ℕ, Function.LeftInverse ((pull ι).lift n) (F.lift n) := by
  obtain ⟨φ,hφ⟩ := two_generators P
  obtain ⟨m⟩ := mean_exists
  let ι := (diag2 P).codRestrict φ.range hφ
  let F := (pull φ.range.subtype).after (doubleMean m P)
  refine ⟨φ,ι,F,fun a b h => diag2_injective P (congrArg Subtype.val h),fun n => ?_⟩
  apply CochainMap.retract
  intro f
  apply gen_ext
  intro x
  rw [pull_gen]
  change (pull φ.range.subtype).act (n+1) ((doubleMean m P).act (n+1) f)
    (gen (ι ∘ x)) = _
  rw [pull_gen]
  exact double_diag m f x

/-- External deflation input, restricted to quotients needed below. -/
def Deflation (P : Type*) [Group P] (n : ℕ) : Prop :=
  ∀ φ : FTwo →* Wreath (Wreath P),
    ∃ D : HBound FTwo n →L[ℝ] HBound φ.range n,
      (∀ x, ‖D x‖ ≤ ‖x‖) ∧ Function.LeftInverse D ((pull φ.rangeRestrict).lift n)

set_option maxHeartbeats 600000 in
theorem free_retract (P : Type*) [Group P] [Countable P] (n : ℕ) (d : Deflation P n) :
    ∃ (S : HBound P n →L[ℝ] HBound FTwo n) (R : HBound FTwo n →L[ℝ] HBound P n),
      (∀ x, ‖S x‖ ≤ ‖x‖) ∧ (∀ x, ‖R x‖ ≤ ‖x‖) ∧ Function.LeftInverse R S := by
  obtain ⟨φ,ι,F,_,hF⟩ := countable_extension P
  obtain ⟨D,hD,hd⟩ := d φ
  let I := pull φ.rangeRestrict
  let R := pull ι
  refine ⟨(I.lift n).comp (F.lift n),(R.lift n).comp D,
    fun x => (I.contraction (F.lift n x)).trans (F.contraction x),
    fun x => (R.contraction (D x)).trans (hD x),?_⟩
  intro x
  change (pull ι).lift n (D ((pull φ.rangeRestrict).lift n (F.lift n x))) = x
  rw [hd (F.lift n x),hF n x]

end
end Bar
end ZeroSeminorm
