module
public import Proofs.Residues
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]
variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} [NeZero N] {a : T → V → ℤ}

def width (a : V → ℤ) := ∑ v, (a v).natAbs
def edge (H : ℕ) (x : ZMod N) : ℝ :=
  if x.val ∈ range H ∪ Ico (N-H) N then 2 else 0

omit [NeZero N] in theorem edge_nn (H : ℕ) (x : ZMod N) : 0 ≤ edge H x := by unfold edge; split <;> norm_num

theorem edge_mean (H : ℕ) : (𝔼 x : ZMod N, edge H x) ≤ 4 * (H:ℝ) / N := by
  let S := range H ∪ Ico (N-H) N
  have t : S.card ≤ 2*H := by
    refine (card_union_le _ _).trans ?_
    rw [card_range,Nat.card_Ico]
    omega
  have e : (univ.filter (fun x : ZMod N => x.val ∈ S)).card ≤ 2*H :=
    le_trans (card_le_card_of_injOn ZMod.val (fun _ hx => (mem_filter.mp hx).2)
      (ZMod.val_injective N).injOn) t
  rw [Fintype.expect_eq_sum_div_card,ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [edge,← sum_filter,sum_const,nsmul_eq_mul]
  have u := Nat.cast_le (α:=ℝ) |>.mpr e
  push_cast at u
  unfold S at u
  linarith

omit [DecidableEq V] in
theorem nowrap (b : V → ℤ) (x : V → ZMod N) {r : V → ℕ} {Q : ℕ} (u : ∀ i, r i ≤ Q)
    (e : edge (width b * Q) (lin b x) ≠ 2) :
    ((lin b (x + fun i => (r i : ZMod N))).val:ℤ) =
      (lin b x).val + ∑ i, b i * (r i : ℤ) := by
  let z : ℤ := ∑ i, b i * (r i : ℤ)
  have f : |z| ≤ ((width b * Q : ℕ):ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [width,sum_mul,Nat.cast_sum,Nat.cast_mul,Int.natCast_natAbs,abs_mul,Int.abs_natCast]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (u i)) (abs_nonneg _)
  have m : (lin b x).val ∉ range (width b * Q) ∪ Ico (N-width b * Q) N :=
    fun h => e (by simp [edge,h])
  simp only [mem_union,mem_range,mem_Ico] at m
  have j := ZMod.val_lt (lin b x)
  obtain ⟨l,h⟩ := abs_le.mp f
  let w : ℤ := (lin b x).val + z
  have p : 0 ≤ w := by unfold w; omega
  have q : w.toNat < N := by unfold w; omega
  have eq : lin b (x + fun i => (r i : ZMod N)) = (w.toNat : ZMod N) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg p,lin_add]
    simp only [w,z,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_sum,
      Int.cast_mul,lin]
  rw [eq,ZMod.val_natCast_of_lt q,Int.toNat_of_nonneg p]

def boundary (a : T → V → ℤ) (Q : ℕ) (x : V → ZMod N) :=
  ∑ i, edge (width (a i)*Q) (lin (a i) x)

def constant (a : T → V → ℤ) : ℝ := ∑ i, 4*(width (a i):ℝ)

theorem boundary_avg (u : ∀ i, ∃ v, IsUnit ((a i v):ZMod N)) (Q : ℕ) :
    (𝔼 x : V → ZMod N, boundary a Q x) ≤ constant a * Q / N := by
  unfold boundary constant
  rw [expect_sum_comm,sum_mul,sum_div]
  refine sum_le_sum fun i _ => ?_
  have t := single_mean (a:=a) (W:=1) i (N:=N) (by simpa using u i) 0 (edge (width (a i)*Q))
  simp only [coef,Nat.cast_one,one_mul,add_zero] at t
  rw [t]
  simpa [mul_assoc] using edge_mean (N:=N) (width (a i)*Q)

end SimplexRemoval.Sieve
