module
public import Proofs.Split

@[expose] public section
noncomputable section
namespace RadicalPC
open Finset
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J
open MvPolynomial
variable {M : Type} [DecidableEq M] [Fintype M] {D : ℕ}
local notation "R" => MvPolynomial (M × J × T) K
local notation "Expn" => (M × J × T) →₀ ℕ

def slice (s : Finset (M × J × T)) (i : M) : Finset (J × T) :=
  univ.filter fun z => (i,z) ∈ s

omit [Fintype M] in
@[simp] theorem slice_mem {s : Finset (M × J × T)} {i : M} {z : J × T} :
    z ∈ slice s i ↔ (i,z) ∈ s := by simp [slice]

omit [Fintype M] in
@[simp] theorem slice_empty (i : M) : slice (∅ : Finset (M × J × T)) i = ∅ := by
  ext; simp

omit [Fintype M] in
theorem slice_union (s a : Finset (M × J × T)) (i : M) :
    slice (s ∪ a) i = slice s i ∪ slice a i := by ext; simp

theorem slice_total (s : Finset (M × J × T)) : ∑ i, (slice s i).card = s.card := by
  simp only [slice,card_filter]
  rw [← sum_product univ univ (fun z => if z ∈ s then 1 else (0 : ℕ)),univ_product_univ]
  simp

omit [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T] [DecidableEq M] [Fintype M] in
theorem exp_bound (e : Expn) : e.support.card ≤ e.sum (fun _ n => n) := by
  calc
    _ = ∑ _ ∈ e.support, 1 := by simp
    _ ≤ _ := sum_le_sum fun x h => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)

theorem slice_bound (e : Expn) (i : M) : (slice e.support i).card ≤ e.sum (fun _ n => n) := by
  apply le_trans _ (exp_bound e)
  rw [← slice_total]
  exact single_le_sum (f := fun i => (slice e.support i).card) (fun _ _ => Nat.zero_le _) (mem_univ i)

def rowExp (T : Type) [Fintype T] (i : M) (j : J) : (M × J × T) →₀ ℕ :=
  Finsupp.indicator ({i} ×ˢ row T j) fun _ _ => 1

omit [Fintype J] [Fintype M] in
@[simp] theorem row_support (i : M) (j : J) :
    (rowExp T i j).support = {i} ×ˢ row T j := by
  ext z
  simp [rowExp,Finsupp.mem_support_iff,Finsupp.indicator_apply]

omit [Fintype J] [Fintype M] in
theorem row_degree (i : M) (j : J) : (rowExp T i j).sum (fun _ n => n) = t := by
  rw [Finsupp.sum,row_support]
  calc
    _ = ∑ _ ∈ ({i} ×ˢ row T j), 1 :=
      sum_congr rfl fun _ h => Finsupp.indicator_of_mem h _
    _ = _ := by simp

omit [Fintype J] [Fintype T] [Fintype M] in
theorem support_plus (e f : Expn) : (e+f).support = e.support ∪ f.support := by
  ext; simp [Finsupp.mem_support_iff]; omega

omit [Fintype M] in
@[simp] theorem slice_row (e : Expn) (i : M) (j : J) :
    slice (e+rowExp T i j).support i = slice e.support i ∪ row T j := by
  ext; simp [support_plus]

omit [Fintype M] in
@[simp] theorem slice_row_ne (e : Expn) {i m : M} (h : m ≠ i) (j : J) :
    slice (e+rowExp T i j).support m = slice e.support m := by
  ext; simp [support_plus,h.symm]

omit [Fintype M] in
@[simp] theorem slice_single (e : Expn) (i : M) (x : J × T) :
    slice (e+Finsupp.single (i,x) 1).support i = insert x (slice e.support i) := by
  ext; simp [support_plus]

omit [Fintype M] in
@[simp] theorem slice_single_ne (e : Expn) {i m : M} (h : m ≠ i) (x : J × T) :
    slice (e+Finsupp.single (i,x) 1).support m = slice e.support m := by
  ext; simp [support_plus,h]

end RadicalPC
