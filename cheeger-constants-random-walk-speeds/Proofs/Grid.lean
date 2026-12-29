module
public import Proofs.Balance
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma

@[expose] public section
noncomputable section
namespace Cheeger
open Finset
variable {G : Type} [Group G]

open Function Classical
variable {n : ℕ} {C : Finset ℕ}

def cube (n : ℕ) (C : Finset ℕ) := Fintype.piFinset (fun _ : C => range n)

theorem mem_cube {w : C → ℕ} : w ∈ cube n C ↔ ∀ i, w i < n := by
  simp [cube,Fintype.mem_piFinset]

theorem cube_size (n : ℕ) (C : Finset ℕ) : (cube n C).card = n^C.card := by
  simp [cube]

def box (n : ℕ) (C : Finset ℕ) := range n ×ˢ cube n C

def changeable (n : ℕ) (C : Finset ℕ) :=
  univ.sigma fun i : C => (cube n C).filter fun w => w i ≠ n-1

theorem changeable_size (hn : 0 < n) (C : Finset ℕ) :
    (changeable n C).card + C.card * n^(C.card-1) = C.card * n^C.card := by
  have hc (i : C) :
      ((cube n C).filter fun w => w i ≠ n-1).card + n^(C.card-1) = n^C.card := by
    have e : ((cube n C).filter fun w => w i = n-1).card = n^(C.card-1) := by
      simpa [cube] using Fintype.card_filter_piFinset_const_eq_of_mem
        (range n) i (mem_range.mpr (show n-1 < n by omega))
    rw [← e,← cube_size n C,add_comm]
    exact card_filter_add_card_filter_not ..
  unfold changeable
  rw [card_sigma]
  simpa [sum_add_distrib] using sum_congr (s₁ := (univ : Finset C)) rfl (fun i _ => hc i)

theorem useful (hn : 0 < n) (sub : C ⊆ range n) :
    C.card * n^C.card ≤ (changeable n C).card + n^C.card := by
  rw [← changeable_size hn C]
  gcongr
  by_cases h : C.card = 0
  · simp [h]
  calc
    _ ≤ n * n^(C.card-1) := Nat.mul_le_mul_right _ ((card_le_card sub).trans_eq (card_range _))
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]

def inc (i : C) (w : C → ℕ) := update w i (w i + 1)

structure Grid (t a : G) (C : Finset ℕ) where
  point : ℕ → (C → ℕ) → G
  inj : Injective (fun y : ℕ × (C → ℕ) => point y.1 y.2)
  time : ∀ i w, t * point i w = point (i+1) w
  lamp : ∀ (i : C) w, a * point i.val w = point i.val (inc i w)

variable {t a : G} (g : Grid t a C)

def Grid.sample (n : ℕ) := (box n C).image fun y => g.point y.1 y.2

theorem Grid.size (n : ℕ) : (g.sample n).card = n*n^C.card := by
  rw [sample,card_image_of_injective _ g.inj,box,card_product,card_range,cube_size]

theorem Grid.first (n : ℕ) : (((n-1)*n^C.card : ℕ) : ℝ) ≤ inside t (g.sample n) := by
  unfold inside
  apply Nat.cast_le.mpr
  rw [← cube_size n C,← card_range (n-1),← card_product]
  apply card_le_card_of_injOn _ _ g.inj.injOn
  rintro ⟨i,w⟩ h
  obtain ⟨hi,hw⟩ := mem_product.mp h
  have hi' := mem_range.mp hi
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(i,w),mem_product.mpr ⟨mem_range.mpr (by omega),hw⟩,rfl⟩,?_⟩
  exact mem_image.mpr ⟨(i+1,w),mem_product.mpr ⟨mem_range.mpr (by omega),hw⟩,(g.time i w).symm⟩

end Cheeger
