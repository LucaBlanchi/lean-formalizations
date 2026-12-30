module

public import Proofs.Single.Exact

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Local
open Matrix Power Power.Congruence
variable {p s : ℕ} [hp : Fact p.Prime]
open Covers Affine
variable (hs : 2 ≤ s)

variable (π : M p s →* Layer p s) (hπ : Function.Surjective π)
    (ht : ∀ g : M p s, proj p (3*s) g.val = 1 → π g = 1)

    {Y I U : Type} [Fintype Y] [Fintype U]
    (F : Y → C (Tokens p) (Layer p s) I)
    (keep : I → Prop) (r : ℕ) (b w u v : ℤ_[p])
    (θ : GroupOf U (column F).word →* Space p s)
    (hf : fitting p (dense p s) π (invmark (mark (Covers.marking r b w u v) keep)) (column F) θ)

open Filter
open scoped Topology
include hπ ht hs hf in
lemma dense_image : DenseRange θ := by
  apply dense_test (stage p hs) (nested p hs)
  intro n g
  let L := stage p hs (n+3*s)
  let := (nested p hs).2.1 (n+3*s)
  let q := QuotientGroup.mk' L
  have he : q.ker = L := QuotientGroup.ker_mk' _
  have hs' := surjects hs q (QuotientGroup.mk'_surjective _) (N:=n+3*s) (m:=n+3*s)
    (by rw [he]) (by rw [he]) π hπ ht (by omega) F keep r b w u v θ hf
  obtain ⟨x,hx⟩ := hs' (q g)
  refine ⟨x,(nested p hs).2.2.1 (Nat.le_add_right n (3*s)) ?_⟩
  rw [← show q.ker = stage p hs (n+3*s) from he,MonoidHom.mem_ker,map_mul,map_inv,
    show q (θ x) = q g from hx,inv_mul_cancel]

variable (c a : ℕ) [Fintype I] (hc'F : calibrated F keep c a)
include hπ ht hs hf hc'F
lemma sequence (K : Type) [Field K] [NeZero (p : K)] (y : ℤ_[p])
    (hl : Tendsto (fun i => 1 + (c * (Affine.total K r b w u v (i+4) : ℤ_[p]) + a)) atTop (𝓝 y))
    (U : ℕ → Subgroup (Space p s)) (hc : Chain U) :
    Tendsto (fun i => (bettiOne K ((U i).comap θ) : ℤ_[p]))
      atTop (𝓝 y) := by
  let f (i : ℕ) := 1 + (c * (Affine.total K r b w u v i : ℤ_[p]) + a)
  have H : Tendsto f atTop (𝓝 y) := (tendsto_add_atTop_iff_nat 4).mp hl
  rw [Metric.tendsto_nhds] at H ⊢
  intro ε he
  obtain ⟨k,hk⟩ := eventually_atTop.mp (H (ε/2) (half_pos he))
  obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p (half_pos he)
  let t := max m (max k (3*s))
  obtain ⟨i,hi⟩ := cofinal U hc.1 hc.2.2.1 hc.2.2.2 (stage p hs t) ((nested p hs).1 _)
  refine eventually_atTop.mpr ⟨i,fun j hj => ?_⟩
  have := hc.2.1 j
  have hc' := nested p hs
  obtain ⟨N,hN⟩ := cofinal (stage p hs) hc'.1 hc'.2.2.1 hc'.2.2.2 (U j) (hc.1 j)
  let q := QuotientGroup.mk' (U j)
  have hq : q.ker = U j := QuotientGroup.ker_mk' _
  obtain ⟨j',hj',eq⟩ := exact_at hs q (QuotientGroup.mk'_surjective _) (N:=N) (m:=t)
    (by rwa [hq]) (by rw [hq]; exact (hc.2.2.1 hj).trans hi) π hπ ht (by unfold t; omega) F keep r b w u v θ hf c a hc'F K
  rw [show (q.comp θ).ker = q.ker.comap θ from rfl,hq] at eq
  have heq : PadicInt.toZModPow t (bettiOne K ((U j).comap θ) : ℤ_[p]) =
      PadicInt.toZModPow t (f j') := by
    simpa only [f,map_natCast,map_add,map_one,map_mul] using eq
  have e : (p:ℝ)^(-(t:ℤ)) ≤ (p:ℝ)^(-(m:ℤ)) := by
    apply zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le)
    exact neg_le_neg (by exact_mod_cast le_max_left m (max k (3*s)))
  apply lt_of_le_of_lt (dist_triangle _ (f j') y)
  rw [← add_halves ε]
  refine add_lt_add (lt_of_le_of_lt ?_ (e.trans_lt hm)) (hk j' (by dsimp [t] at hj'; omega))
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,heq,sub_self]

lemma all_chains (y : ℕ → ℤ_[p])
    (hl : ∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [CharP K q],
      Tendsto (fun i => 1 + (c * (Affine.total K r b w u v (i+4) : ℤ_[p]) + a))
        atTop (𝓝 (y q))) :
    InjectiveAcross (GroupOf U (column F).word) (Space p s) y := by
  refine ⟨θ,hf.1,dense_image hs π hπ ht F keep r b w u v θ hf,?_⟩
  intro q hq K _ _
  have : NeZero (p : K) := ⟨Weyl.characteristic_ne K hp.out hq⟩
  exact sequence hs π hπ ht F keep r b w u v θ hf c a hc'F K _ (hl q hq K)

end Local
end PadicBetti.Single
