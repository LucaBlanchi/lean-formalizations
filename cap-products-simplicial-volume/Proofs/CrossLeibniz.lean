module

public import Proofs.CrossComplex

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

variable {V : Type v} [AddCommGroup V] [Module D V]

def evalPair (a : X _⦋d⦌ → D) (b : X _⦋q⦌ → D →ₗ[D] V) (x : X _⦋n⦌) : D →ₗ[ℤ] V where
  toFun := fun r => a (front d x) • b (back q x) r
  map_add' := by intros; simp only [map_add, smul_add]
  map_smul' := by
    intro k r
    simp only [RingHom.id_apply, map_zsmul, smul_comm _ k]

theorem cycle_pair (c : Ch D X (n+1)) (hc : G.isCycle c)
    (a : X _⦋d⦌ → D) (ha : ∀ g x, a (G.act g x) = a x * (G.ρ g⁻¹).val)
    (b : X _⦋q⦌ → D →ₗ[D] V) (hb : ∀ g x r, b (G.act g x) r = b x (r * (G.ρ g).val))
    (hsub : ∀ x ∈ A.obj _, ∀ r, b x r = 0) (h : d+q=n) :
    (∑ j : c.support, (δ ℤ a (front (d+1) j.val) • b (back q j.val) (c j) +
      (-1:ℤ)^d • (a (front d j.val) • δ ℤ (fun y => b y (c j)) (back (q+1) j.val)))) = 0 := by
  let F : Ch D X n →ₗ[ℤ] V := Finsupp.lsum ℤ (evalPair a b)
  have hz : G.source n ≤ F.ker := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x,hx,r,rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lsum_single]
      change a _ • b (back q x) r = 0
      rw [hsub _ (show back q x ∈ A.obj _ from A.map (segment q n (n-q)).op hx), smul_zero]
    · rintro _ ⟨g,x,r,rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero,
        Finsupp.lsum_single, Finsupp.lsum_single]
      change a _ • b _ r = a _ • b _ _
      rw [show front d (G.act g x) = G.act g (front d x) from G.natural g x (segment d n 0),
        show back q (G.act g x) = G.act g (back q x) from G.natural g x (segment q n (n-q)),
        ha, hb, mul_smul, ← map_smul, smul_eq_mul, mul_assoc]
  have hp := LinearMap.mem_ker.mp (hz (show ∑ j : c.support, edge j.val (c j) ∈ G.source n from hc))
  rw [map_sum] at hp
  refine Eq.trans (sum_congr rfl fun j _ => ?_) hp
  simp only [F, edge, map_sum, map_zsmul, Finsupp.lsum_single]
  exact (leibniz a (fun y => b y (c j)) j.val h).symm

theorem cap_kills_exacts (c : Ch D X m) (hc : G.isCycle c)
    (d : ℕ) (hd : d ≤ m) : G.cob d ≤ (G.cap c d).ker := by
  cases d with
  | zero =>
    intro a ha
    have hz : a.val = 0 := (Submodule.mem_bot D).mp ha
    rw [show a = 0 by exact Subtype.ext hz]
    exact zero_mem _
  | succ d =>
    cases m with
    | zero => omega
    | succ n =>
      rintro a ha
      obtain ⟨b,hb,hb'⟩ : ∃ b : X _⦋d⦌ → D,
        (∀ g x, b (G.act g x) = b x * (G.ρ g⁻¹).val) ∧ δ ℤ b = a.val := ha
      let q := n+1-(d+1)
      have h := G.cycle_pair c hc b hb (G.cls (q := q)) G.cls_equiv
        (fun _ hx => G.cls_sub hx) (by unfold q; omega)
      have hcl (r : D) (x : X _⦋q+1⦌) : δ ℤ (fun y => G.cls y r) x = 0 :=
        G.cls_closed q r x
      simp only [hb', hcl, smul_zero, add_zero] at h
      rw [LinearMap.mem_ker, cap, LinearMap.comp_apply, G.weighted, testChain,
        Finsupp.lsum_apply, Finsupp.sum,
        ← Finset.sum_attach c.support (fun x => G.test a q x (c x))]
      rw [Finset.univ_eq_attach] at h
      exact h

end Deck

end
end CapVolume
