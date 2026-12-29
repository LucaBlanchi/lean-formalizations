module

public import Proofs.Descent

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset Filter
open scoped Topology

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]

theorem tally_eq (E : Type) [Field E] [Algebra K E] [NeZero (p : K)] [NeZero (p : E)]
    (r : ℕ) (b w u v : ℤ_[p]) (M : ℕ) :
    tally K r b w u v M = tally E r b w u v M := by
  unfold tally offset
  simp only [descent (K := K) E]

theorem simultaneous (S : Set ℕ) (z : ℤ) :
    ∃ (r : ℕ) (b w u v : ℤ_[p]) (y : ℕ → ℤ_[p]), r < p^4 ∧
      residue b 1=1 ∧ residue w 1=1 ∧ residue u 1=1 ∧ residue v 1=1 ∧
      (∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [CharP K q],
        Tendsto (fun n => (tally K r b w u v (n+4) : ℤ_[p])) atTop (𝓝 (y q))) ∧
      Outcome p S z y := by
  obtain ⟨r,b,w,u,v,y,hr,hb,hw,hu,hv,ht,hO⟩ := realization (p := p) S z
  refine ⟨r,b,w,u,v,y,hr,hb,hw,hu,hv,?_,hO⟩
  intro q hq K f t
  have : NeZero (p : K) := ⟨Weyl.characteristic_ne K hp.out hq⟩
  have : NeZero (p : AlgebraicClosure K) :=
    ⟨Weyl.characteristic_ne (AlgebraicClosure K) hp.out hq⟩
  simp_rw [tally_eq (K := K) (AlgebraicClosure K)]
  exact ht q hq (AlgebraicClosure K)

theorem one_value (z : ℤ_[p]) :
    ∃ (r : ℕ) (b : ℤ_[p]), r < p^4 ∧ residue b 1=1 ∧
      ∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [CharP K q],
        Tendsto (fun n => (tally K r b 1 1 1 (n+4) : ℤ_[p])) atTop (𝓝 z) := by
  obtain ⟨r,b,hr,hb,ho⟩ := offset_limit z
  refine ⟨r,b,hr,hb,?_⟩
  intro q hq K f t
  have : NeZero (p : K) := ⟨Weyl.characteristic_ne K hp.out hq⟩
  have : NeZero (p : AlgebraicClosure K) :=
    ⟨Weyl.characteristic_ne (AlgebraicClosure K) hp.out hq⟩
  have h1 : residue (1:ℤ_[p]) 1 = 1 := by
    simp [residue,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp.out.one_lt]
  have e (M : ℕ) : Module.finrank (AlgebraicClosure K)
      (inputs 1 true (AlgebraicClosure K) (1:ℤ_[p]) 1 1 M) = 0 := by
    rw [dimension 1 true hp.out.one_lt q h1 h1 h1]
    apply sum_eq_zero
    intro i hi
    apply ite_eq_right
    intro h
    have hl := h.1
    have hd := h.2.1
    have hn : 1 < p^(i-2) := Nat.one_lt_pow (by omega) hp.out.one_lt
    have ht : 1 < p^(i-2+1) := Nat.one_lt_pow (by omega) hp.out.one_lt
    simp only [digitAt,residue,map_one,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt ht,
      Nat.div_eq_of_lt hn] at hd
    exact Nat.zero_ne_one hd
  simp_rw [tally_eq (K := K) (AlgebraicClosure K),tally,e,add_zero]
  exact ho q hq (AlgebraicClosure K)

end PadicBetti.Affine
