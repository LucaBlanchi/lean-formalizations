module

public import Proofs.Single.Adjust

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
open Affine Filter
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime]

def fits (d a r : ℕ) (b w u v : ℤ_[p]) (y : ℕ → ℤ_[p]) : Prop :=
  ∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [CharP K q],
    Tendsto (fun n => 1 + (factor p d * (Affine.total K r b w u v (n+4) : ℤ_[p]) +
      ((1+(p-1)*a : ℕ) : ℤ_[p]))) atTop (𝓝 (y q))

lemma uniform (d : ℕ) (B : ℤ_[p]) :
    ∃ (a r : ℕ) (b : ℤ_[p]), a < p^(2*d+1) ∧ fits d a r b 1 1 1 (fun _ => B) := by
  obtain ⟨a,x,ha,hx⟩ := adjust d B
  obtain ⟨r,b,hr,_,h⟩ := one_value x
  refine ⟨a,r,b,ha,?_⟩
  intro q hq K _ _
  have : NeZero (p : K) := ⟨Weyl.characteristic_ne K hp.out hq⟩
  apply transfer hr
  rw [← hx]
  exact tendsto_const_nhds.add ((tendsto_const_nhds.mul (h q hq K)).add tendsto_const_nhds)

lemma selective (p d : ℕ) [hp : Fact p.Prime] (S : Set ℕ) (z : ℤ) :
    ∃ (a r : ℕ) (b w u v : ℤ_[p]) (y : ℕ → ℤ_[p]),
      a < p^(2*d+1) ∧ fits d a r b w u v y ∧ Outcome p S z y := by
  let c := factor p d
  have hc : (c:ℤ)*((p:ℤ)-1) ≠ 0 := by
    have := hp.out.two_le
    unfold c factor
    have : 0 < p-1 := by omega
    exact mul_ne_zero (by positivity) (by omega)
  obtain ⟨w,u,v,B,y,hw,hu,hv,ht,hO⟩ := characteristic_limit (p:=p) S z 2 1 1
    (by decide) ((c:ℤ)*((p:ℤ)-1)) hc
  obtain ⟨a,x,ha,hx⟩ := adjust d B
  obtain ⟨r,b,hr,_,ho⟩ := offset_limit x
  refine ⟨a,r,b,w,u,v,y,ha,?_,hO⟩
  intro q hq K _ _
  have : NeZero (p : K) := ⟨Weyl.characteristic_ne K hp.out hq⟩
  have : NeZero (p : AlgebraicClosure K) :=
    ⟨Weyl.characteristic_ne (AlgebraicClosure K) hp.out hq⟩
  apply transfer hr
  simp_rw [tally_eq (K := K) (AlgebraicClosure K)]
  have H := ((ho q hq (AlgebraicClosure K)).sub_const x).const_mul (c : ℤ_[p])
  have W := H.add ((tendsto_add_atTop_iff_nat 3).mpr (ht q hq))
  simp only [sub_self,mul_zero,zero_add] at W
  refine W.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [tally]
  rw [Nat.cast_add,contribution q hw hu hv (n+3),← hx]
  have hsc : increments 2 1 1 ((c:ℤ)*((p:ℤ)-1)) w u v q (n+3) =
      c * increments 2 1 1 ((p:ℤ)-1) w u v q (n+3) := by
    simp only [increments,Finset.mul_sum,mul_ite,mul_zero,Int.cast_mul,Int.cast_natCast,mul_assoc]
  rw [hsc]
  unfold c
  ring

end PadicBetti.Single
