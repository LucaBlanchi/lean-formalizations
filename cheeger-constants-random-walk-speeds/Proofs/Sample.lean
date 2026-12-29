module
public import Proofs.Grid
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Cheeger
open Finset
variable {G : Type} [Group G]

open Classical
variable {n : ℕ} {C : Finset ℕ} {t a : G} (g : Grid t a C)

theorem Grid.second (sub : C ⊆ range n) :
    ((changeable n C).card : ℝ) ≤ inside a (g.sample n) := by
  unfold inside
  apply Nat.cast_le.mpr
  let f (z : Σ _ : C, C → ℕ) := g.point z.1.val z.2
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨i,w⟩ h
    obtain ⟨_,hw⟩ := mem_sigma.mp h
    obtain ⟨hc,he⟩ := mem_filter.mp hw
    have mem : inc i w ∈ cube n C := by
      rw [mem_cube] at hc ⊢
      intro j
      by_cases hj : j = i
      · subst j
        rw [inc,Function.update_self]
        have : w i < n := hc i
        change w i ≠ n-1 at he
        omega
      rw [inc,Function.update_of_ne hj]
      exact hc j
    have hI := sub i.property
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(i.val,w),mem_product.mpr ⟨hI,hc⟩,rfl⟩,
      mem_image.mpr ⟨(i.val,inc i w),mem_product.mpr ⟨hI,mem⟩,(g.lamp i w).symm⟩⟩
  · rintro ⟨i,w⟩ _ ⟨j,v⟩ _ e
    have eq := @g.inj (i.val,w) (j.val,v) e
    have ei : i = j := Subtype.ext (congrArg Prod.fst eq)
    have ew : w = v := congrArg Prod.snd eq
    rw [ei,ew]

theorem Grid.upper {θ : ℝ} (hn : 0 < n) (sub : C ⊆ range n)
    (hc : n * θ ≤ C.card + 1) :
    ratio t a (g.sample n) ≤ (1-θ)/2 + 3/(2*n) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 := g.first n
  have h2 := g.second sub
  have h3 := (Nat.cast_le (α := ℝ)).mpr (useful hn sub)
  rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_pow] at h1
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_pow] at h3
  have hm := mul_le_mul_of_nonneg_right hc (pow_nonneg pos.le C.card)
  rw [ratio,g.size,Nat.cast_mul,Nat.cast_pow,sub_le_comm,le_div_iff₀ (by positivity)]
  have he : (3 / (2 * (n:ℝ))) * (2 * (n*n^C.card)) = 3*n^C.card := by field_simp
  rw [sub_mul,add_mul,he]
  linarith

theorem upper_bound {θ : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∃ C : Finset ℕ, C ⊆ range n ∧ n * θ ≤ C.card + 1 ∧ Nonempty (Grid t a C))
    (c : ℝ) (hc : ∀ F : Finset G, F.Nonempty → c ≤ ratio t a F) : c ≤ (1-θ)/2 := by
  by_contra! hlt
  have pos : 0 < c - (1-θ)/2 := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (3 / (c - (1-θ)/2))
  have p : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have pn : 0 < n := by exact_mod_cast p
  obtain ⟨S,sub,he,⟨u⟩⟩ := h n pn
  have ne : (u.sample n).Nonempty := card_pos.mp (by rw [u.size]; positivity)
  have bd := (hc _ ne).trans (u.upper pn sub he)
  rw [div_lt_iff₀ pos] at hn
  have hi : 3/(2*(n:ℝ)) < c-(1-θ)/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

end Cheeger
