module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Tactic.Abel

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical

variable (K Γ : Type) [Field K] [Group Γ]

/-- First cohomology with trivial coefficients, as additive characters. -/
def first : Submodule K (Γ → K) where
  carrier := {d | ∀ x y, d (x*y) = d x + d y}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro f g hf hg x y
    simp only [Pi.add_apply, hf x y, hg x y]
    abel
  smul_mem' := by
    intro a f hf x y
    simp only [Pi.smul_apply, hf x y, smul_add]

def bettiOne := Module.finrank K (first K Γ)

variable {Γ} {Q : Type} [Group Q] (ρ : Γ →* Q)

/-- A 1-cocycle for the regular cover, with the right action on vertices. -/
def crossed : Submodule K (Γ → Q → K) where
  carrier := {d | ∀ x y q, d (x*y) q = d x q + d y (q*ρ x)}
  zero_mem' := by intro x y q; simp
  add_mem' := by
    intro f g hf hg x y q
    simp only [Pi.add_apply, hf x y q, hg x y q]
    abel
  smul_mem' := by
    intro a f hf x y q
    simp only [Pi.smul_apply, hf x y q, smul_add]

variable {K ρ}

theorem crossed_identity (d : crossed K ρ) (x y : Γ) (q : Q) :
    d.val (x*y) q = d.val x q + d.val y (q*ρ x) := d.property x y q

theorem first_add (f : first K Γ) (x y : Γ) : f.val (x*y) = f.val x + f.val y :=
  f.property x y

theorem first_unit (f : first K Γ) : f.val 1 = 0 := by
  simpa using (first_add f 1 1).symm

theorem first_inv (f : first K Γ) (x : Γ) : f.val x⁻¹ = - f.val x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← first_add, inv_mul_cancel, first_unit]

variable {u : Q → Γ} (hu : ∀ q, ρ (u q) = q)

def edge (q : Q) (x : Γ) (hu : ∀ v, ρ (u v) = v) : ρ.ker :=
  ⟨u q * x * (u (q * ρ x))⁻¹, by simp [MonoidHom.mem_ker,hu]⟩

theorem edge_mul (q : Q) (x y : Γ) :
    edge q (x*y) hu = edge q x hu * edge (q*ρ x) y hu := by
  ext
  simp [edge, mul_assoc]

def restrict (K : Type) [Field K] (ρ : Γ →* Q) : crossed K ρ →ₗ[K] first K ρ.ker where
  toFun d := ⟨fun x => d.val x.val 1, by
    intro x y
    simpa [MonoidHom.mem_ker.mp x.property] using crossed_identity d x.val y.val 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem decomposition (d : crossed K ρ) (q : Q) (x : Γ) :
    d.val x q = (restrict K ρ d).val (edge q x hu) +
      d.val (u (q*ρ x)) 1 - d.val (u q) 1 := by
  have e : (edge q x hu).val * u (q*ρ x) = u q * x := by simp [edge]
  have h := congrArg (fun y => d.val y 1) e
  rw [crossed_identity,crossed_identity,MonoidHom.mem_ker.mp (edge q x hu).property,
    hu,one_mul,one_mul] at h
  change _ = d.val (edge q x hu).val 1 + _ - _
  rw [h,add_sub_cancel_left]

def assemble (f : first K ρ.ker) (v : Q → K) (hu : ∀ q, ρ (u q) = q) : crossed K ρ :=
  ⟨fun x q => f.val (edge q x hu) + v (q*ρ x) - v q, by
    intro x y q
    dsimp only
    rw [edge_mul,first_add,map_mul,mul_assoc]
    abel⟩

def basepoint (hu : ∀ q, ρ (u q) = q) : ρ.ker := ⟨u 1, MonoidHom.mem_ker.mpr (hu 1)⟩

theorem assemble_restrict (f : first K ρ.ker) (v : Q → K) :
    restrict K ρ (assemble f v hu) = f := by
  ext x
  have e : edge 1 x.val hu = basepoint hu * x * (basepoint hu)⁻¹ := by
    ext
    simp [edge,basepoint,MonoidHom.mem_ker.mp x.property]
  change f.val (edge 1 x.val hu) + v (1*ρ x.val) - v 1 = _
  rw [e,first_add,first_add,first_inv,MonoidHom.mem_ker.mp x.property,one_mul]
  abel

theorem assemble_section (f : first K ρ.ker) (v : Q → K) (q : Q) :
    (assemble f v hu).val (u q) 1 + (v 1 - f.val (basepoint hu)) = v q := by
  have e : edge 1 (u q) hu = basepoint hu := by
    ext
    simp [edge,basepoint,hu]
  change f.val (edge _ _ hu) + v (1*ρ (u q)) - v 1 + _ = _
  rw [e,hu,one_mul]
  abel

/-- An explicit degree-one form of Shapiro's lemma. The extra scalar
accounts for constants in the space of vertex functions. -/
def shapiro (K : Type) [Field K] (ρ : Γ →* Q) (hρ : Function.Surjective ρ) :
    (crossed K ρ × K) ≃ₗ[K] first K ρ.ker × (Q → K) := by
  choose u hu using hρ
  refine LinearEquiv.ofBijective
    (⟨⟨fun d => (restrict K ρ d.1,fun q => d.1.val (u q) 1 + d.2),?_⟩,?_⟩ :
      (crossed K ρ × K) →ₗ[K] first K ρ.ker × (Q → K)) ?_
  · intro d e
    ext
    · rfl
    · simp
      abel
  · intro a d
    ext
    · rfl
    · simp [mul_add]
  · constructor
    · rintro ⟨d,a⟩ ⟨e,b⟩ h
      change (restrict K ρ d,fun q => d.val (u q) 1 + a) =
        (restrict K ρ e,fun q => e.val (u q) 1 + b) at h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      have hh : d=e := by
        ext x q
        rw [decomposition hu d q x,decomposition hu e q x,h₁]
        have hq := congrFun h₂ q
        have hx := congrFun h₂ (q*ρ x)
        calc
          _ = (restrict K ρ e).val (edge q x hu) + (d.val (u (q*ρ x)) 1 + a) -
              (d.val (u q) 1 + a) := by abel
          _ = _ := by rw [hq,hx]; abel
      subst e
      exact Prod.ext rfl (add_left_cancel (congrFun h₂ 1))
    · rintro ⟨f,v⟩
      exact ⟨(assemble f v hu,v 1 - f.val (basepoint hu)),
        Prod.ext (assemble_restrict hu f v) (funext (assemble_section hu f v))⟩

end PadicBetti.Covers
