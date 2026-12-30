module

public import Proofs.Persistent.Main
import Mathlib.Tactic.Positivity

/-! A carry argument bounds all path distances. Oddness forces
one nearly maximal distance and removes a free parameter. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {α : Type} [DecidableEq α] {S : Finset α} {f : α → ℕ} {u : α}
    {B d n N j h i : ℕ} {a : Trace B} {z : Mask}

lemma carry_floor (e : 2^h ∣ ∑ i ∈ S, 2^f i) (m : u ∈ S) : h ≤ f u + S.card := by
  induction S using Finset.strongInductionOn generalizing f u with
  | _ S ih =>
    by_cases hf : Set.InjOn f S
    · obtain ⟨x,p,t⟩ := exists_min_image S f ⟨u,m⟩
      by_contra! h'
      have lt : f x < h := by have := t u m;omega
      have dv : 2^(f x+1) ∣ ∑ i ∈ S.erase x, 2^f i := by
        refine dvd_sum fun i hi => Nat.pow_dvd_pow _ ?_
        obtain ⟨v,q⟩ := mem_erase.mp hi
        exact lt_of_le_of_ne (t i q) (fun w => v (hf q p w.symm))
      have d := dvd_trans (Nat.pow_dvd_pow _ lt) e
      rw [←add_sum_erase _ _ p] at d
      have b := (Nat.dvd_add_left dv).mp d
      have := Nat.le_of_dvd (by positivity) b
      rw [pow_succ] at this
      have : 0 < (2:ℕ)^f x := by positivity
      omega
    unfold Set.InjOn at hf
    push Not at hf
    obtain ⟨x,p,y,q,v,t⟩ := hf
    let F (i : α) := if i=x then f i+1 else f i
    have d : 2^h ∣ ∑ i ∈ S.erase y, 2^F i := by
      have w : ∑ i ∈ S, 2^f i = ∑ i ∈ S.erase y, 2^F i := by
        simpa [F] using merge_sum p q t v (fun _ => 1) rfl
      rwa [←w]
    have b := card_erase_add_one q
    by_cases l : u=y
    · subst u
      have k := ih _ (erase_ssubset q) d (mem_erase.mpr ⟨t,p⟩)
      simp [F] at k
      omega
    have k := ih _ (erase_ssubset q) d (mem_erase.mpr ⟨l,m⟩)
    unfold F at k
    split at k <;> omega

lemma max_path (e : Ends a N j n) (p : Odd n) (b : B ≤ 6*d) (l : j ≤ d) :
    ∃ z ∈ paths a B, N ≤ dist a z+B ∧ dist a z ≤ N+d+2^(6*d) ∧
      ∀ y ∈ paths a B, dist a y ≤ dist a z := by
  obtain ⟨z,m,g⟩ := exists_max_image (paths a B) (dist a) ⟨∅,mem_paths.mpr (empty _ le_rfl)⟩
  have t := (mem_paths.mp m).clock
  have u := path_sum e
  have low : N ≤ dist a z+B := by
    by_contra! h
    have v : 2^(B+a.t B+1) ∣ ∑ y ∈ paths a B, 2^exponent a N j y := by
      refine dvd_sum fun y hy => Nat.pow_dvd_pow _ ?_
      unfold exponent
      have := g y hy
      omega
    rw [u,mul_comm n,pow_succ] at v
    exact p.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity) v)
  have f : 2^(B+a.t B) ∣ ∑ y ∈ paths a B, 2^exponent a N j y := by
    rw [u];exact dvd_mul_left _ _
  have bound := carry_floor f m
  unfold exponent at bound
  have r := (paths_bound a B).trans (Nat.pow_le_pow_right (by decide : 0 < 2) b)
  exact ⟨z,m,low,by omega,g⟩

lemma free_param (b : B ≤ 6*d) (m : z ∈ paths a B) (low : N ≤ dist a z+B)
    (hi : 6*d*threshold d + 6*d < N) : ∃ i ∈ z, i ∈ long a (threshold d) B := by
  by_contra! h
  have l : dist a z ≤ 6*d*threshold d := by
    have u : dist a z ≤ ∑ _ ∈ z, threshold d := by
      apply sum_le_sum
      intro i w
      exact le_of_not_gt fun v => h i w (mem_long.mpr ⟨(mem_paths.mp m).lt w,v⟩)
    rw [sum_const,smul_eq_mul] at u
    exact u.trans (Nat.mul_le_mul_right _ ((card_le_card (mem_paths.mp m).sub).trans
      ((card_range _).le.trans b)))
  omega

end ChainLengths.Gains
