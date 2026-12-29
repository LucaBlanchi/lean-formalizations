module

public import Proofs.Compare
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.Commensurable

@[expose] public noncomputable section

namespace ProfiniteFibres

open Classical

abbrev Lattice (ι : Type) := Multiplicative (ι → ℤ)
abbrev Space (ι : Type) := ι → ℚ
abbrev GL (ι : Type) := Space ι ≃ₗ[ℚ] Space ι

variable {ι : Type}

def inc (x : Lattice ι) : Space ι := fun i => x.toAdd i

def extendQ [Finite ι] (T : Lattice ι →* Lattice ι) : Space ι →ₗ[ℚ] Space ι :=
  (Pi.basisFun ℚ ι).constr ℚ (fun i => inc (T (Multiplicative.ofAdd (Pi.basisFun ℤ ι i))))

lemma inc_one : inc (1 : Lattice ι) = 0 := by ext i; simp [inc]
lemma inc_mul (x y : Lattice ι) : inc (x*y) = inc x + inc y := by ext i; simp [inc]

lemma inc_injective : Function.Injective (inc (ι:=ι)) := by
  intro x y he
  apply Multiplicative.toAdd.injective
  funext i
  exact Int.cast_injective (α:=ℚ) (congrFun he i)

lemma inc_basis [Finite ι] (i : ι) :
    inc (Multiplicative.ofAdd (Pi.basisFun ℤ ι i)) = Pi.basisFun ℚ ι i := by
  ext j
  simp [inc,Pi.basisFun_apply,Pi.single_apply]

lemma extendQ_inc [Finite ι] (T : Lattice ι →* Lattice ι) (x : Lattice ι) :
    extendQ T (inc x) = inc (T x) := by
  let f : (ι → ℤ) →+ Space ι := AddMonoidHom.mk' (fun y => extendQ T (inc (.ofAdd y)))
    (fun y z => by rw [show Multiplicative.ofAdd (y+z) = Multiplicative.ofAdd y * Multiplicative.ofAdd z by rfl,inc_mul,map_add])
  let g : (ι → ℤ) →+ Space ι := AddMonoidHom.mk' (fun y => inc (T (.ofAdd y)))
    (fun y z => by rw [show Multiplicative.ofAdd (y+z) = Multiplicative.ofAdd y * Multiplicative.ofAdd z by rfl,map_mul,inc_mul])
  have he : f.toIntLinearMap = g.toIntLinearMap := by
    apply (Pi.basisFun ℤ ι).ext
    intro i
    change extendQ T (inc (.ofAdd (Pi.basisFun ℤ ι i))) = inc (T (.ofAdd (Pi.basisFun ℤ ι i)))
    rw [inc_basis,extendQ,Module.Basis.constr_basis]
  exact DFunLike.congr_fun he x.toAdd

lemma extendQ_ne [Finite ι] {T : Lattice ι →* Lattice ι} (h : T ≠ 1) : extendQ T ≠ 0 := by
  intro he
  apply h
  apply MonoidHom.ext
  intro x
  apply inc_injective
  rw [← extendQ_inc,he,LinearMap.zero_apply,MonoidHom.one_apply,inc_one]

lemma lift_intertwiner [Finite ι] {W : Type} [Group W] (σ : W →* MulAut (Lattice ι))
    (ρ : W →* GL ι) (hρ : ∀ w a, ρ w (inc a) = inc (σ w a))
    (T : Lattice ι →* Lattice ι) (x y : W) (h : ∀ a, T (σ x a) = σ y (T a)) :
    ∀ a, extendQ T (ρ x a) = ρ y (extendQ T a) := by
  have he : (extendQ T).comp (ρ x).toLinearMap = (ρ y).toLinearMap.comp (extendQ T) := by
    apply (Pi.basisFun ℚ ι).ext
    intro i
    rw [← inc_basis]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,hρ,extendQ_inc,h]
  exact fun a => DFunLike.congr_fun he a

end ProfiniteFibres
