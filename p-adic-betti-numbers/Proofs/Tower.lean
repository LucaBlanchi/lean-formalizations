module

public import Proofs.Count

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset Filter
open scoped Topology

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]

theorem tower_limit {r : ℕ} (hr : r < p^4) {b w u v : ℤ_[p]} {y : ℤ_[p]}
    [NeZero (p : K)]
    (h : Tendsto (fun n => (tally K r b w u v (n+4) : ℤ_[p])) atTop (𝓝 y)) :
    Tendsto (fun n => (1 + (total K r b w u v (n+4) : ℤ_[p]))) atTop (𝓝 (1+y)) := by
  apply Tendsto.add tendsto_const_nhds
  apply total_limit
  have e (n : ℕ) := gates_eq (K := K) hr.le (by omega : 0 < n+4)
  simp only [projected,e]
  exact h

theorem shift_outcome {S : Set ℕ} {z : ℤ} {y : ℕ → ℤ_[p]} (h : Outcome p S (z-1) y) :
    Outcome p S z (fun q => 1+y q) := by
  refine ⟨?_,?_,?_⟩
  · intro q hq hS
    obtain ⟨n,hn⟩ := h.1 q hq hS
    exact ⟨1+n,by simp [hn]⟩
  · intro hz q hq hS
    simp [h.2.1 hz q hq hS]
  · simpa only [Int.cast_one,PadicInt.coe_add,PadicInt.coe_one] using
      independent_translate h.2.2 1

/-- The arithmetic and finite-module assertion for the affine model,
including all auxiliary variables and the Euler shift. -/
theorem prescribe_tower (S : Set ℕ) (z : ℤ) :
    ∃ (r : ℕ) (b w u v : ℤ_[p]) (y : ℕ → ℤ_[p]), r < p^4 ∧
      residue b 1=1 ∧ residue w 1=1 ∧ residue u 1=1 ∧ residue v 1=1 ∧
      (∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [CharP K q],
        Tendsto (fun n => 1 + (total K r b w u v (n+4) : ℤ_[p])) atTop (𝓝 (y q))) ∧
      Outcome p S z y := by
  obtain ⟨r,b,w,u,v,y,hr,hb,hw,hu,hv,ht,hO⟩ := simultaneous (p := p) S (z-1)
  refine ⟨r,b,w,u,v,_,hr,hb,hw,hu,hv,?_,shift_outcome hO⟩
  intro q hq K f t
  have : NeZero (p : K) := ⟨Weyl.characteristic_ne K hp.out hq⟩
  exact tower_limit hr (ht q hq K)

/-- The same finite systems, with all three marked comparison powers set
to the first power, realize any common p-adic value. -/
theorem common_tower (z : ℤ_[p]) :
    ∃ (r : ℕ) (b : ℤ_[p]), r < p^4 ∧ residue b 1=1 ∧
      ∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [CharP K q],
        Tendsto (fun n => 1 + (total K r b 1 1 1 (n+4) : ℤ_[p])) atTop (𝓝 z) := by
  obtain ⟨r,b,hr,hb,ho⟩ := one_value (z-1)
  refine ⟨r,b,hr,hb,?_⟩
  intro q hq K f t
  have : NeZero (p : K) := ⟨Weyl.characteristic_ne K hp.out hq⟩
  simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right] using tower_limit hr (ho q hq K)

end PadicBetti.Affine
