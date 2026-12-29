module

public import Proofs.CrossBalance

@[expose] public section

open scoped Simplicial ENNReal
open Finset MeasureTheory
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
  {m n d q : ℕ}

namespace Deck
variable (G : Deck A Γ D)

theorem cap_congr (c b : Ch D X m) (h : G.homologous c b)
    (d : ℕ) (hd : d ≤ m) : G.cap c d = G.cap b d := by
  apply LinearMap.ext
  intro a
  let q := m-d
  let F := G.testChain a q m
  have hz : Submodule.span ℤ {z | ∃ x r, z = edge (D := D) (X := X) (n := m) x r} ≤
      F.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    let B := fun y : X _⦋q⦌ => G.cls y r
    have h₁ : ∀ y, δ ℤ a.val y = 0 := a.property.1
    have h₂ : ∀ y, δ ℤ B y = 0 := G.cls_closed q r
    unfold F edge
    simp only [map_sum, map_zsmul, G.test_single]
    have hl := leibniz a.val B x (by unfold q; omega : d+q=m)
    rw [h₁, h₂, zero_smul, smul_zero, smul_zero, add_zero] at hl
    exact hl
  have hf := LinearMap.mem_ker.mp (sup_le (G.test_zero a q m) hz h)
  rw [map_sub, sub_eq_zero] at hf
  rw [cap, cap, LinearMap.comp_apply, LinearMap.comp_apply, G.weighted, G.weighted]
  exact hf

/-- A relative cycle with conjugate coefficient action annihilates all
lower-degree words of the same parity under the target tensor relations. -/
theorem cancel_words (c : Ch D X m) (hc : G.isCycle c)
    (d e : ℕ) (hde : d < e) (hem : e ≤ m) (hp : d % 2 = e % 2)
    (a : G.coc d) : G.read c (m-e) (G.eval c d a) = 0 := by
  cases m with
  | zero => omega
  | succ n =>
    let q := n+1-e
    have h := LinearMap.mem_ker.mp (G.test_zero a q n
      (show ∑ j : c.support, edge j.val (c j) ∈ G.source n from hc))
    rw [map_sum] at h
    let k := (e-d-2)/2
    have hk : n+1 = d + (2*k+2) + q := by unfold k q; omega
    apply (IsUnit.smul_eq_zero (IsUnit.pow d (IsUnit.neg (isUnit_one (M := ℤ))))).mp
    rw [G.weighted, testChain, Finsupp.lsum_apply, Finsupp.sum,
      ← Finset.sum_attach c.support (fun x => G.test a (n+1-e) x (c x)), smul_sum]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h
    simp only [edge, map_sum, map_zsmul, G.test_single]
    exact (cancel_on_simplex a.val _ a.property.1 (G.cls_closed q (c j)) j.val k hk).symm

theorem dimension_bound (L : Dimension D) (b c : Ch D X m) (hc : G.isCycle c)
    (heq : G.homologous c b) (ε : ℕ) :
    G.parity L b ε ≤ ∑ j : c.support, L.size ↥(D ∙ c j) := by
  let s := degrees m ε
  let W := fun d => (G.eval c d).range
  let B := fun d => G.read c (m-d)
  have he (d : ℕ) (hd : d ∈ s) : d ≤ m ∧ d % 2 = ε :=
    ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1), (mem_filter.mp hd).2⟩
  have h : ∀ i ∈ s, ∀ j ∈ s, i < j → W i ≤ (B j).ker := by
    rintro i hi j hj hij _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (G.cancel_words c hc i j hij (he j hj).1
      ((he i hi).2.trans (he j hj).2.symm) a)
  have hlo : G.parity L b ε = ∑ d ∈ s, L.size ((W d).map (B d)) := by
    refine sum_congr rfl fun d hd => ?_
    rw [← G.cap_congr c b heq d (he d hd).1, cap, LinearMap.range_comp]
  have H := L.layers (M := ↥c.support → D) (T := fun i => G.Output (m-i)) W B s h
  apply le_trans hlo.le
  apply le_trans H
  refine L.coords (fun j : c.support => D ∙ c j) univ (s.sup W).subtype ?_ ?_
  · have hw (j : c.support) : s.sup W ≤ (D ∙ c j).comap (LinearMap.proj j) := by
      refine Finset.sup_le ?_
      rintro d _ _ ⟨a,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨a.val (front d j.val), rfl⟩
    exact fun x j => hw j x.property
  · intro x hx
    exact Subtype.ext (funext fun j => hx j (mem_univ _))

end Deck

end
end CapVolume
