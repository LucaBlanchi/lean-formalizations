module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Tactic.Abel

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Finset Module
variable {p a d : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [CommRing B]
    [Algebra ℤ_[p] B]

theorem padic_approx (x : ℤ_[p]) (s : ℕ) :
    ∃ z : ℤ,∃ y : ℤ_[p],x = (z:ℤ_[p]) + (p^s:ℕ) • y := by
  let z : ℤ := (PadicInt.toZModPow s x).val
  have hh : x - z ∈ RingHom.ker (PadicInt.toZModPow s : ℤ_[p] →+* ZMod (p^s)) := by
    rw [RingHom.mem_ker,map_sub,map_intCast]
    simp [z]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at hh
  obtain ⟨y,hy⟩ := hh
  exact ⟨z,y,by rw [nsmul_eq_mul,Nat.cast_pow,← hy]; abel⟩

theorem padic_reflect (z : ℤ) {s : ℕ} (h : ∃ y : ℤ_[p],(z : ℤ_[p]) = (p^s:ℕ) • y) :
    ((p^s:ℕ):ℤ) ∣ z := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← map_intCast (PadicInt.toZModPow s),
    ← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  simpa only [dvd_def,nsmul_eq_mul,Nat.cast_pow] using h

/-- A basis-compatible integral model for the completed order. -/
structure Completion (p d : ℕ) [Fact p.Prime] (O B : Type) [CommRing O] [CommRing B]
    [Algebra ℤ_[p] B] where
  f : O →+* B
  b : Basis (Fin d) ℤ O
  c : Basis (Fin d) ℤ_[p] B
  eq : ∀ i,f (b i) = c i

namespace Completion
variable (D : Completion p d O B)

theorem approx (x : B) (s : ℕ) :
    ∃ z : O,∃ y : B,x = D.f z + (p^s:ℕ) • y := by
  choose v w h using fun i => padic_approx (D.c.repr x i) s
  refine ⟨∑ i,v i • D.b i, ∑ i,w i • D.c i,?_⟩
  rw [map_sum,Finset.smul_sum,← sum_add_distrib]
  conv_lhs => rw [← D.c.sum_repr x]
  refine sum_congr rfl fun i _ => ?_
  rw [h i,add_smul,map_zsmul,D.eq,smul_assoc,Int.cast_smul_eq_zsmul]

theorem reflect (z : O) {s : ℕ} (h : ∃ y : B,D.f z = (p^s:ℕ) • y) :
    ∃ x : O,z = (p^s:ℕ) • x := by
  obtain ⟨y,hy⟩ := h
  have he (i) : ((p^s:ℕ) : ℤ) ∣ D.b.repr z i := by
    apply padic_reflect
    refine ⟨D.c.repr y i,?_⟩
    have hh := congrArg (D.c.coord i) hy
    rw [map_nsmul] at hh
    refine Eq.trans ?_ hh
    conv_rhs => rw [← D.b.sum_repr z,map_sum]
    simp only [map_sum,map_zsmul,D.eq]
    simp [Basis.coord_apply,Finsupp.single_apply]
  choose t ht using he
  refine ⟨∑ i,t i • D.b i,?_⟩
  rw [← natCast_zsmul,Finset.smul_sum]
  simp only [smul_smul,← ht,Basis.sum_repr]

def entry : (Fin a → O) →ₗ[ℤ] (Fin a → B) :=
  { toFun := fun x i => D.f (x i)
    map_add' := fun x y => by ext; simp
    map_smul' := fun x y => by ext; simp }

theorem entry_approx (x : Fin a → B) (s : ℕ) :
    ∃ z : Fin a → O,∃ y : Fin a → B,x = D.entry z + (p^s:ℕ) • y := by
  choose z y h using fun i => D.approx (x i) s
  exact ⟨z,y,funext h⟩

theorem entry_reflect (z : Fin a → O) {s : ℕ} (h : ∃ y : Fin a → B,D.entry z = (p^s:ℕ) • y) :
    ∃ x : Fin a → O,z = (p^s:ℕ) • x := by
  obtain ⟨y,hy⟩ := h
  choose x hx using fun i => D.reflect (z i) (s := s) ⟨y i,congrFun hy i⟩
  exact ⟨x,funext hx⟩

end Completion
end
end Matrices.LocalOrder
