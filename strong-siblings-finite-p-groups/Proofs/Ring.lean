module
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Identities
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.RingTheory.WittVector.Compare
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

open TruncatedWittVector

abbrev W (p : ℕ) (K : Type) := TruncatedWittVector p 2 K
abbrev R (p : ℕ) := W p (ZMod p)

def red (p : ℕ) [Fact p.Prime] : W p K →+* K where
  toFun := coeff 0
  map_zero' := coeff_zero p 2 K 0
  map_one' := WittVector.one_coeff_zero p K
  map_add' x y := by
    obtain ⟨a,rfl⟩ := WittVector.truncate_surjective p 2 K x
    obtain ⟨b,rfl⟩ := WittVector.truncate_surjective p 2 K y
    rw [← map_add]
    exact WittVector.add_coeff_zero _ _
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := WittVector.truncate_surjective p 2 K x
    obtain ⟨b,rfl⟩ := WittVector.truncate_surjective p 2 K y
    rw [← map_mul]
    exact WittVector.mul_coeff_zero _ _

def up (p : ℕ) [Fact p.Prime] : K →* W p K :=
  (WittVector.truncate 2).toMonoidHom.comp (WittVector.teichmuller p)

omit [CharP K p] in
@[simp] theorem red_up (x : K) : red p (up p x) = x :=
  WittVector.teichmuller_coeff_zero p x

omit [CharP K p] in
theorem red_surj : Function.Surjective (red p (K := K)) := fun x => ⟨up p x,red_up x⟩

theorem coeff1 (a : W p K) : coeff 1 (p • a) = red p a ^ p := by
  obtain ⟨a,rfl⟩ := WittVector.truncate_surjective p 2 K a
  rw [nsmul_eq_mul, mul_comm, ← map_natCast (WittVector.truncate 2), ← map_mul]
  exact WittVector.mul_charP_coeff_succ _ 0

@[simp] theorem red_p (a : W p K) : red p (p • a) = 0 := by
  simp [nsmul_eq_mul]

theorem p_eq_iff (a b : W p K) : p • a = p • b ↔ red p a = red p b := by
  constructor
  · intro h
    apply frobenius_inj K p
    change red p a ^ p = red p b ^ p
    rw [← coeff1, ← coeff1,h]
  · intro h
    ext i
    fin_cases i
    · exact (red_p _).trans (red_p _).symm
    · exact (coeff1 a).trans ((congrArg (· ^ p) h).trans (coeff1 b).symm)

def inc (p : ℕ) [Fact p.Prime] [CharP K p] : K →+ W p K where
  toFun x := p • up p x
  map_zero' := by exact ((p_eq_iff (up p 0) 0).mpr (by simp)).trans (smul_zero p)
  map_add' x y := by rw [← smul_add,p_eq_iff]; simp

@[simp] theorem red_inc (x : K) : red p (inc p x) = 0 := red_p _
@[simp] theorem inc_red (a : W p K) : inc p (red p a) = p • a :=
  (p_eq_iff _ _).mpr (red_up _)

theorem inc_inj : Function.Injective (inc p (K := K)) := by
  intro x y h
  simpa using (p_eq_iff (up p x) (up p y)).mp h

variable [Fintype K]

theorem ker_red {a : W p K} (ha : red p a = 0) : ∃ x, a = inc p x := by
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective (frobenius_inj K p) (coeff 1 a)
  refine ⟨x,?_⟩
  ext i
  fin_cases i
  · exact ha.trans (red_inc _).symm
  · change coeff 1 a = coeff 1 (p • up p x)
    rw [coeff1,red_up]; exact hx.symm

theorem ker_red' {a : W p K} (ha : red p a = 0) : ∃ x : W p K, a = p • x := by
  obtain ⟨x,rfl⟩ := ker_red ha
  exact ⟨up p x,rfl⟩

omit [Fintype K] in section
@[simp] theorem inc_mul (x : K) (a : W p K) : inc p x * a = inc p (x * red p a) := by
  change (p • up p x) * a = p • up p _
  rw [smul_mul_assoc,p_eq_iff]; simp

@[simp] theorem mul_inc (x : K) (a : W p K) : a * inc p x = inc p (red p a * x) := by
  rw [mul_comm,inc_mul,mul_comm]

@[simp] theorem p_inc (x : K) : p • inc p x = 0 := by
  rw [← inc_red,red_inc,map_zero]

@[simp] theorem pp (a : W p K) : p • p • a = 0 := by
  rw [← inc_red,red_p,map_zero]

end
