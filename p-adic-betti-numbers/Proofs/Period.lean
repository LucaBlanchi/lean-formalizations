module

public import Proofs.FibreSum
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical

variable {Γ Q R : Type} [Group Γ] [Group Q] [Group R]

/-- First return of the vertical orbit to the horizontal subgroup. -/
def Period (a h : Q) (d : ℕ) := ∀ n : ℕ, a^n ∈ Subgroup.zpowers h ↔ d ∣ n

theorem has_period (a h : Q) {N : ℕ} (hN : 0 < N) (ha : a^N=1) :
    ∃ d : ℕ, d ∣ N ∧ Period a h d := by
  have E : ∃ d : ℕ, 0 < d ∧ a^d ∈ Subgroup.zpowers h :=
    ⟨N,hN,by rw [ha]; exact Subgroup.one_mem _⟩
  let d := Nat.find E
  obtain ⟨hd,hp⟩ := Nat.find_spec E
  have H : Period a h d := by
    intro n
    constructor
    · intro he
      apply Nat.dvd_of_mod_eq_zero
      by_contra hn
      apply Nat.find_min E (Nat.mod_lt n hd)
      refine ⟨Nat.pos_of_ne_zero hn,?_⟩
      rw [show n%d=n-d*(n/d) by have := Nat.mod_add_div n d; omega,pow_sub _ (Nat.mul_div_le n d),pow_mul]
      exact Subgroup.mul_mem _ he (Subgroup.inv_mem _ (Subgroup.pow_mem _ hp _))
    · rintro ⟨k,rfl⟩
      rw [pow_mul]
      exact Subgroup.pow_mem _ hp _
  exact ⟨d,(H N).mp (by rw [ha]; exact Subgroup.one_mem _),H⟩

theorem period_map (π : Q →* R) {a h : Q} {d m : ℕ}
    (hd : Period a h d) (hm : Period (π a) (π h) m) : m ∣ d := by
  apply (hm d).mp
  obtain ⟨i,e⟩ := Subgroup.mem_zpowers_iff.mp ((hd d).mpr dvd_rfl)
  exact Subgroup.mem_zpowers_iff.mpr ⟨i,by rw [← map_zpow,e,map_pow]⟩

theorem power_inv {V : Type} (f : Γ → V) (h : Γ) (hf : ∀ x, f (x*h) = f x)
    (x : Γ) (n : ℕ) : f (x*h^n) = f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← mul_assoc,hf,ih]

theorem period_transfer [Finite Q] (π : Γ →* Q) (σ : Γ →* R) (a h : Γ) (d : ℕ)
    (hp : Period (π a) (π h) d) (hs : Period (σ a) (σ h) d)
    {V : Type} (f : Γ → V) (hf : ∀ x, f (x*h) = f x)
    (hπ : ∀ x y, π x = π y → f x = f y)
    (i j k l : ℕ) (e : σ (a^i*h^k) = σ (a^j*h^l)) : f (a^i*h^k) = f (a^j*h^l) := by
  wlog hij : i ≤ j generalizing i j k l
  · exact (this j i l k e.symm (le_of_not_ge hij)).symm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add,mul_assoc,map_mul,map_mul] at e
  have e' : σ h ^ k = σ a ^ n * σ h ^ l := by
    simpa using mul_left_cancel e
  have H : σ a ^ n ∈ Subgroup.zpowers (σ h) := by
    rw [eq_mul_inv_of_mul_eq (e'.symm)]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
      (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
  have D := (hp n).mpr ((hs n).mp H)
  obtain ⟨r,hr⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite (π h)).mem_powers_iff_mem_zpowers.mpr D)
  rw [power_inv f h hf,power_inv f h hf,pow_add,← power_inv f h hf (a^i) r]
  apply hπ
  simp [hr]

theorem fixed_transfer {K : Type} [Field K] [Finite Q]
    (π : Γ →* Q) (σ : Γ →* R) (hsur : Function.Surjective σ)
    (a h : Γ) (gen : ∀ g, ∃ i j : ℕ, g = a^i*h^j) (d : ℕ)
    (hp : Period (π a) (π h) d) (hs : Period (σ a) (σ h) d)
    (f : Γ → K) (hf : ∀ x, f (x*h) = f x)
    (hπ : f ∈ LinearMap.range (Expr.pull K π)) : f ∈ LinearMap.range (Expr.pull K σ) := by
  apply Expr.factors σ hsur
  intro x y e
  obtain ⟨i,k,rfl⟩ := gen x
  obtain ⟨j,l,rfl⟩ := gen y
  apply period_transfer π σ a h d hp hs f hf _ i j k l e
  obtain ⟨g,rfl⟩ := hπ
  exact fun _ _ H => congrArg g H

end PadicBetti.Covers
