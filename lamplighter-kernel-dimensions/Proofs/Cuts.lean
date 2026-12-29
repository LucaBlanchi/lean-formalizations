module

public import Proofs.Regular

@[expose] public noncomputable section

namespace LampKernel

open scoped ComplexInnerProductSpace
open Classical

variable {G : Type} [Group G]

/-- Commuting involutions. The coordinate test distinguishes the two
possible values at i and is unchanged by lamps at other positions. -/
structure Lamps (G : Type) [Group G] where
  l : ℤ → G
  l_sq : ∀ i, l i * l i = 1
  ll : ∀ i j, l i * l j = l j * l i
  test : ℤ → G → Prop
  flip : ∀ i g, test i (l i * g) ↔ ¬ test i g
  keep : ∀ i j g, i ≠ j → (test i (l j * g) ↔ test i g)

/-- True means the +1 eigenspace and false the −1 eigenspace. -/
def sign (b : Bool) : ℂ := if b then 1 else -1

abbrev Tests := List (ℤ × Bool)

/-- Positions −1 and n are cuts. The n interior positions are uncut. -/
def pattern (n : ℕ) : Tests :=
  (-1,false) :: ((n : ℤ),false) :: (List.range n).map (fun i : ℕ => ((i : ℤ),true))

theorem mem_pattern (n : ℕ) (i : ℤ) (b : Bool) :
    (i,b) ∈ pattern n ↔
    (i = -1 ∧ b = false) ∨ (i = n ∧ b = false) ∨ (0 ≤ i ∧ i < n ∧ b = true) := by
  simp only [pattern, List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_range]
  refine or_congr_right (or_congr_right ?_)
  constructor
  · rintro ⟨j,hj,h,rfl⟩
    exact ⟨by omega,by omega,rfl⟩
  · rintro ⟨hi,hj,rfl⟩
    exact ⟨i.toNat,by omega,by omega,rfl⟩

theorem pattern_distinct (n : ℕ) : ((pattern n).map Prod.fst).Nodup := by
  have inj : Function.Injective (fun i : ℕ => (i : ℤ)) := Int.ofNat_injective
  simp only [pattern, List.map_cons, List.map_map, List.nodup_cons,
    List.mem_cons, List.mem_map, List.mem_range, Function.comp_apply]
  refine ⟨?_,?_,List.nodup_range.map (f := fun i : ℕ => (i : ℤ)) inj⟩
  · rintro (h|⟨j,_,hj⟩) <;> omega
  · rintro ⟨j,hj,h⟩; omega

namespace Lamps

variable (S : Lamps G)

/-- Simultaneous eigenvalue conditions. -/
def Matches (xs : Tests) (v : Space G) :=
  ∀ i b, (i,b) ∈ xs → reg (S.l i) v = sign b • v

/-- Projection onto a simultaneous lamp pattern. -/
def proj : Tests → Space G →ₗ[ℂ] Space G
  | [] => 1
  | (i,b) :: xs => (2 : ℂ)⁻¹ • (proj xs + sign b • (reg (S.l i) * proj xs))

theorem proj_cons (i : ℤ) (b : Bool) (xs : Tests) (u : Space G) :
    S.proj ((i,b)::xs) u =
    (2 : ℂ)⁻¹ • (S.proj xs u + sign b • reg (S.l i) (S.proj xs u)) := by
  rw [proj]
  rfl

theorem proj_matches (xs : Tests) (v : Space G) : S.Matches xs (S.proj xs v) := by
  induction xs with
  | nil => simp [Matches]
  | cons p xs ih =>
    obtain ⟨j,d⟩ := p
    intro i b h
    rw [S.proj_cons, map_smul, map_add, map_smul]
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [reg_inv (S.l_sq _)]
      cases b <;> simp [sign] <;> module
    · rw [reg_comm (S.ll i j), ih i b h, map_smul]
      module

theorem proj_inner {xs : Tests} {v : Space G} (hv : S.Matches xs v) (w : Space G) :
    ⟪S.proj xs w, v⟫ = ⟪w,v⟫ := by
  induction xs with
  | nil => simp [proj]
  | cons p xs ih =>
    obtain ⟨i,b⟩ := p
    have hm := hv i b (by simp)
    rw [S.proj_cons, inner_smul_left, inner_add_left, inner_smul_left,
      reg_symm (S.l_sq _), hm, inner_smul_right,
      ih (fun j d h => hv j d (List.mem_cons_of_mem _ h))]
    rw [RCLike.conj_inv, RCLike.conj_ofNat]
    cases b <;> norm_num [sign] <;> ring

theorem proj_inner' {xs : Tests} {v : Space G} (hv : S.Matches xs v) (w : Space G) :
    ⟪v,S.proj xs w⟫ = ⟪v,w⟫ := by
  rw [← inner_conj_symm, S.proj_inner hv, inner_conj_symm]

theorem proj_fixed {xs : Tests} {v : Space G} (hv : S.Matches xs v) : S.proj xs v = v := by
  induction xs with
  | nil => simp [proj]
  | cons p xs ih =>
    obtain ⟨i,b⟩ := p
    rw [S.proj_cons, ih (fun j d h => hv j d (List.mem_cons_of_mem _ h)), hv i b (by simp)]
    cases b <;> simp [sign] <;> module

theorem proj_reg {xs : Tests} {g : G} (hg : ∀ i, S.l i * g = g * S.l i) (v : Space G) :
    S.proj xs (reg g v) = reg g (S.proj xs v) := by
  induction xs with
  | nil => simp [proj]
  | cons p xs ih =>
    obtain ⟨i,b⟩ := p
    rw [S.proj_cons, S.proj_cons, ih, reg_comm (hg i), map_smul, map_add, map_smul]

theorem proj_lamp {xs : Tests} {i : ℤ} {b : Bool} (h : (i,b) ∈ xs) (v : Space G) :
    S.proj xs (reg (S.l i) v) = sign b • S.proj xs v := by
  rw [S.proj_reg (fun j => S.ll j i)]
  exact S.proj_matches xs v i b h

theorem proj_zero {xs : Tests} {g h : G} {D : Type} (f : G → D)
    (hf : ∀ i b, (i,b) ∈ xs → ∀ y, f (S.l i * y) = f y) (hne : f g ≠ f h) :
    S.proj xs (delta g) h = 0 := by
  induction xs generalizing h with
  | nil =>
    have hh : h ≠ g := fun e => hne (congrArg f e.symm)
    simp [proj, delta_apply, hh]
  | cons p xs ih =>
    obtain ⟨i,b⟩ := p
    have ih' := fun {y : G} (hy : f g ≠ f y) =>
      ih (fun k a hk => hf k a (List.mem_cons_of_mem _ hk)) hy
    have hep : f g ≠ f ((S.l i)⁻¹ * h) := by
      rw [inv_eq_of_mul_eq_one_left (S.l_sq _), hf i b (by simp)]
      exact hne
    rw [S.proj_cons]
    simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply,
      reg_apply, ih' hne, ih' hep, smul_zero, add_zero]

theorem proj_diagonal {xs : Tests} (hd : (xs.map Prod.fst).Nodup) (g : G) :
    S.proj xs (delta g) g = ((2 : ℂ)⁻¹)^xs.length := by
  induction xs with
  | nil => simp [proj, delta_apply]
  | cons p xs ih =>
    obtain ⟨i,b⟩ := p
    obtain ⟨hi,hd'⟩ := List.nodup_cons.mp hd
    have h0 : S.proj xs (delta g) (S.l i * g) = 0 := by
      apply S.proj_zero (S.test i)
      · intro j d hj y
        have hn : i ≠ j := by
          rintro rfl
          exact hi (List.mem_map.mpr ⟨(i,d),hj,rfl⟩)
        exact propext (S.keep i j y hn)
      · rw [propext (S.flip i g)]; exact fun h => iff_not_self h.to_iff
    rw [S.proj_cons]
    simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply,
      reg_apply, inv_eq_of_mul_eq_one_left (S.l_sq _), ih hd', h0, mul_zero,
      add_zero, List.length_cons, smul_eq_mul, pow_succ']

end Lamps

end LampKernel
