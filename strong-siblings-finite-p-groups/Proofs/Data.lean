module
public import Proofs.Projection
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
noncomputable section
namespace StrongSiblings
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]

structure Data (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] where
  B : PowerBasis (ZMod p) K
  dim : 1 < B.dim
  φ : W p K →+ R p
  unit : red p (φ 1) ≠ 0

theorem data_exists (hd : 1 < Module.finrank (ZMod p) K) : Nonempty (Data p K) := by
  obtain ⟨φ,hφ⟩ := projection (p := p) (K := K)
  let B := Field.powerBasisOfFiniteOfSeparable (ZMod p) K
  exact ⟨⟨B, B.finrank ▸ hd,φ,hφ⟩⟩

namespace Data
variable (D : Data p K)
abbrev α := D.B.gen

theorem not_base (a b : ZMod p) (h : algebraMap (ZMod p) K a +
    algebraMap (ZMod p) K b * D.α = 0) : a = 0 ∧ b = 0 := by
  let i : Fin D.B.dim := ⟨0,by have := D.dim; omega⟩
  let j : Fin D.B.dim := ⟨1,D.dim⟩
  have hn : i ≠ j := by simp [i,j]
  have h' : a • D.B.basis i + b • D.B.basis j = 0 := by
    simpa [i,j,D.B.basis_eq_pow,Algebra.smul_def] using h
  constructor
  · simpa only [map_add,map_smul,map_zero,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,hn,hn.symm,ite_true,ite_false,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero] using congrArg (D.B.basis.coord i) h'
  · simpa only [map_add,map_smul,map_zero,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,hn,hn.symm,ite_true,ite_false,smul_eq_mul,mul_one,mul_zero,zero_add,add_zero] using congrArg (D.B.basis.coord j) h'

def f : K →ₗ[ZMod p] ZMod p :=
  AddMonoidHom.toZModLinearMap p
    { toFun := fun x => red p (D.φ (up p x))
      map_zero' := by
        apply inc_inj (p := p)
        rw [inc_red,← map_nsmul D.φ, show p • up p (0 : K) = 0 from map_zero (inc p)]
        simp
      map_add' := fun x y => by
        apply inc_inj (p := p)
        rw [map_add (inc p),inc_red,inc_red,inc_red,← map_nsmul D.φ,← map_nsmul D.φ,← map_nsmul D.φ,
          show p • up p (x+y) = p • up p x + p • up p y from map_add (inc p) x y,map_add] }

@[simp] theorem f_one : D.f 1 ≠ 0 := by
  change red p (D.φ (up p 1)) ≠ 0
  rw [map_one]; exact D.unit

@[simp] theorem φ_inc (x : K) : D.φ (inc p x) = inc p (D.f x) := by
  exact (map_nsmul D.φ p (up p x)).trans (inc_red _).symm

@[simp] theorem red_φ (x : W p K) : red p (D.φ x) = D.f (red p x) := by
  apply inc_inj (p := p)
  rw [inc_red,← D.φ_inc,inc_red,map_nsmul]

def pair (g : K →ₗ[ZMod p] ZMod p) : K →ₗ[ZMod p] Module.Dual (ZMod p) K :=
  LinearMap.mk₂ (ZMod p) (fun x y => g (x*y))
    (by intros; simp [add_mul]) (by intros; simp )
    (by intros; simp [mul_add]) (by intros; simp )

theorem duality (g : K →ₗ[ZMod p] ZMod p) (hg : g ≠ 0) :
    Function.Bijective (pair g) := by
  suffices hi : Function.Injective (pair g) from
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  apply hg
  ext y
  have hy : g (x * (y/x)) = 0 := DFunLike.congr_fun hx (y/x)
  rwa [mul_div_cancel₀ _ hn] at hy

theorem onto_pair (a b : ZMod p) : ∃ t, D.f t = a ∧ D.f (D.α*t) = b := by
  let M : K →ₗ[ZMod p] ZMod p × ZMod p := D.f.prod (pair D.f D.α)
  suffices h : LinearMap.range M = ⊤ by
    obtain ⟨x,hx⟩ := LinearMap.range_eq_top.mp h (a,b)
    exact ⟨x,Prod.mk.inj hx⟩
  by_contra h
  obtain ⟨g,hg,hg'⟩ := (LinearMap.range M).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  let s := g (1,0)
  let t := g (0,1)
  have eg (x y : ZMod p) : g (x,y) = s*x + t*y := by
    rw [show (x,y) = x • ((1,0) : ZMod p × ZMod p) + y • ((0,1) : ZMod p × ZMod p) by
      ext <;> simp,map_add,map_smul,map_smul]
    simp [s,t,mul_comm]
  have hh : pair D.f (algebraMap (ZMod p) K s + algebraMap (ZMod p) K t * D.α) = 0 := by
    ext x
    have H : g (D.f x,D.f (D.α*x)) = 0 := hg' (LinearMap.mem_range_self M x)
    rw [eg] at H
    change D.f ((_ + _) * x) = 0
    rw [add_mul,mul_assoc,← Algebra.smul_def,← Algebra.smul_def,map_add,map_smul,map_smul]
    exact H
  have nz : D.f ≠ 0 := fun h0 => D.f_one (DFunLike.congr_fun h0 1)
  obtain ⟨hs,ht⟩ := D.not_base s t ((duality D.f nz).1 (hh.trans (map_zero _).symm))
  apply hg
  apply LinearMap.ext; rintro ⟨x,y⟩
  simp [eg,hs,ht]

