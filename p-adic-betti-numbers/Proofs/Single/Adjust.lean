module

public import Proofs.Single.Sequence

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
open Affine Filter
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime]

lemma adjust (d : ℕ) (B : ℤ_[p]) :
    ∃ (a : ℕ) (x : ℤ_[p]), a < p^(2*d+1) ∧
      1 + ((factor p d : ℤ_[p]) * x + ((1+(p-1)*a : ℕ) : ℤ_[p])) = B := by
  obtain ⟨y,hy⟩ := (show (p:ℤ_[p])-1 ∣ B-2 from unit_pm.dvd)
  let a := (PadicInt.toZModPow (2*d+1) y).val
  have h : (p : ℤ_[p])^(2*d+1) ∣ y - a := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,
      RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  obtain ⟨x,hx⟩ := h
  refine ⟨a,x,ZMod.val_lt _,?_⟩
  simp only [factor,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub hp.out.pos,Nat.cast_one]
  linear_combination -hy - ((p:ℤ_[p])-1) * hx

lemma transfer {r : ℕ} (hr : r < p^4) {b w u v : ℤ_[p]} {y : ℤ_[p]}
    {K : Type} [Field K] [NeZero (p : K)] (c a : ℕ)
    (h : Tendsto (fun n => 1 + (c * (tally K r b w u v (n+4) : ℤ_[p]) + a)) atTop (𝓝 y)) :
    Tendsto (fun n => 1 + (c * (Affine.total K r b w u v (n+4) : ℤ_[p]) + a)) atTop (𝓝 y) := by
  have e : Tendsto (fun n => (Affine.total K r b w u v (n+4) : ℤ_[p]) -
      tally K r b w u v (n+4)) atTop (𝓝 0) := by
    apply tends_of_residues
    intro n
    rw [map_sub,map_natCast,map_natCast,projected_mod,projected,gates_eq hr.le (by omega),tally,offset,sub_self,map_zero]
  have H := (e.const_mul (c : ℤ_[p])).add h
  simp only [mul_zero,zero_add] at H
  refine H.congr' (Eventually.of_forall fun n => ?_)
  dsimp
  ring

end PadicBetti.Single
