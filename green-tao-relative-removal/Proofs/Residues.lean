module
public import Proofs.Rows
public import Mathlib.Data.Nat.ChineseRemainder
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]


theorem modunion (h : PrimeSet A) (B : Finset ℕ) :
    modulus (A ∪ B) ≤ modulus A * modulus B := by
  rw [modulus,modulus,modulus,← prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (modpos (h.sub inter_subset_left))

def support (z : T → Two) := univ.biUnion (fun i => (z i).1 ∪ (z i).2)
theorem mem_support {z : T → Two} : p ∈ support z ↔ ∃ i, active p (z i) := by
  simp [support,active]

theorem modbound [DecidableEq T] (h : PrimeSet P) {z : T → Two} (t : z ∈ tuples T P R) :
    support z ⊆ P ∧ modulus (support z) ≤ R^(2*Fintype.card T) := by
  have v (i) := mem_product.mp (Fintype.mem_piFinset.mp t i)
  have e (i) : (z i).1 ∪ (z i).2 ⊆ P :=
    union_subset (memD.mp (v i).1).1 (memD.mp (v i).2).1
  refine ⟨biUnion_subset.mpr fun i _ => e i,?_⟩
  have u (S : Finset T) : modulus (S.biUnion (fun i => (z i).1 ∪ (z i).2)) ≤ R^(2*S.card) := by
    induction S using Finset.induction_on with
    | empty => simp [modulus]
    | @insert i S a ih =>
      rw [biUnion_insert,card_insert_of_notMem a,Nat.mul_add,Nat.mul_one,pow_add,mul_comm _ (R^2)]
      refine (modunion (h.sub (e i)) _).trans (Nat.mul_le_mul ?_ ih)
      rw [pow_two]
      exact (modunion (h.sub (memD.mp (v i).1).1) _).trans
        (Nat.mul_le_mul (memD.mp (v i).1).2 (memD.mp (v i).2).2)
  exact u univ

abbrev Sample (P : Finset ℕ) (V : Type) := ∀ p : P, V → ZMod p.val
variable {V : Type}

theorem realize (h : PrimeSet P) (s : A ⊆ P) (x : Sample P V) :
    ∃ r : V → ℕ, (∀ v, r v < modulus A) ∧
      ∀ p : P, p.val ∈ A → ∀ v, (r v : ZMod p.val) = x p v := by
  have pos : ∀ i ∈ A, i ≠ 0 := fun _ e => (h _ (s e)).ne_zero
  have pair : Set.Pairwise (A : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun _ e _ f u => (Nat.coprime_primes (h _ (s e)) (h _ (s f))).mpr u
  let b (v : V) (p : ℕ) := if hp : p ∈ P then (x ⟨p,hp⟩ v).val else 0
  let y (v : V) := Nat.chineseRemainderOfFinset (b v) id A pos pair
  refine ⟨fun v => (y v).val,fun v => Nat.chineseRemainderOfFinset_lt_prod (b v) id pos pair,?_⟩
  intro p hp v
  let : NeZero p.val := ⟨(h _ p.property).ne_zero⟩
  have e := (ZMod.natCast_eq_natCast_iff _ _ p.val).mpr ((y v).property _ hp)
  simpa [b,p.property] using e

theorem pi_mean {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
    (f : ∀ i, X i → ℝ) :
    (𝔼 x : ∀ i, X i, ∏ i, f i (x i)) = ∏ i, 𝔼 y, f i y := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_pi,Nat.cast_prod,
    prod_div_distrib,Fintype.prod_sum]

variable [Fintype V] [DecidableEq V]
def simulated (a : T → V → ℤ) (W : ℕ) (b : T → ℕ) (z : T → Two) (x : Sample P V) :=
  ∏ p : P, ∏ i, term p.val (z i) (coef (a i) W (x p) + (b i : ZMod p.val))

theorem simulate_mean [∀ p : P, Fact p.val.Prime]
    (a : T → V → ℤ) (W : ℕ) (b : T → ℕ) (z : T → Two) :
    (𝔼 x : Sample P V, simulated a W b z x) = ∏ p ∈ P, kernel a W b p z := by
  rw [← prod_attach P (fun p => kernel a W b p z)]
  unfold simulated
  rw [pi_mean (X:=fun p : P => V → ZMod p.val)
    (fun p y => ∏ i, term p.val (z i) (coef (a i) W y + (b i : ZMod p.val)))]
  apply prod_congr rfl
  intro p _
  rw [kernel,dite_eq_left (show p.val.Prime from Fact.out)]; rfl

end SimplexRemoval.Sieve
