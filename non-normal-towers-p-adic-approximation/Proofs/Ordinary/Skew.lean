module
public import Proofs.WedgeChange
public import Proofs.UniversalBoundary

@[expose] public noncomputable section
namespace NonNormalTower.Ordinary
open Function Finset Filter
open scoped Classical

open Monoid Mapping
variable {p : ℕ} {R : Type} [CommRing R]

@[ext] structure Skew (B : Type) (R : Type) where
  base : B
  cost : B → R

namespace Skew
variable {B : Type} [Group B]

instance : Mul (Skew B R) where
  mul a b := ⟨a.base*b.base,fun z => a.cost (b.base*z) + b.cost z⟩
instance : One (Skew B R) where
  one := ⟨1,fun _ => 0⟩
instance : Inv (Skew B R) where
  inv a := ⟨a.base⁻¹,fun z => -a.cost (a.base⁻¹*z)⟩
lemma mu (a b : Skew B R) : a*b = ⟨a.base*b.base,fun z => a.cost (b.base*z) + b.cost z⟩ := rfl
lemma un : (1 : Skew B R) = ⟨1,fun _ => 0⟩ := rfl
lemma iv (a : Skew B R) : a⁻¹ = ⟨a.base⁻¹,fun z => -a.cost (a.base⁻¹*z)⟩ := rfl
instance : Group (Skew B R) where
  one_mul a := by ext <;> simp [mu,un]
  mul_one a := by ext <;> simp [mu,un]
  mul_assoc a b c := by ext <;> simp [mu,mul_assoc,add_assoc]
  inv_mul_cancel a := by ext <;> simp [mu,un,iv]

def fst : Skew B R →* B where
  toFun := base
  map_mul' _ _ := rfl
  map_one' := rfl

lemma prod (a b : Skew B R) (z : B) : (a*b).cost z = a.cost (b.base*z) + b.cost z := rfl

lemma pow (a : Skew B R) (z : B) (n : ℕ) :
    (a^n).cost z = ∑ i ∈ range n, a.cost (a.base^i*z) := by
  induction n with
  | zero => rw [pow_zero,sum_range_zero];rfl
  | succ n ih =>
    rw [pow_succ',prod,ih,sum_range_succ,add_comm]
    rw [show (a^n).base = a.base^n from map_pow fst a n]

end Skew

abbrev Edges (p : ℕ) (R : Type) := ∀ _i : Roles p, (GroupAt p → R) × (GroupAt p → R)
abbrev Faces (p : ℕ) (R : Type) := Roles p → GroupAt p → R

def stem (p : ℕ) (i : Roles p) : GroupAt p :=
  CoprodI.of (M:=Factors p) (i:=i) (t (magnitude p i))

def grad (u : GroupAt p → R) : Edges p R :=
  fun i => (fun z => u (circle p i*z)-u z, fun z => u (stem p i*z)-u z)

def bd (c : Edges p R) : Faces p R :=
  fun i => coB R (A:=magnitude p i) (universalSheet p i) (c i)

lemma formula (c : Edges p R) (i : Roles p) (z : GroupAt p) :
    bd c i z = (c i).1 ((stem p i)⁻¹*z) +
      (c i).2 (circle p i*((stem p i)⁻¹*z)) - (c i).2 ((stem p i)⁻¹*z) -
        ∑ j ∈ range (magnitude p i), (c i).1 (circle p i^j*z) := by
  let f := CoprodI.of (M:=Factors p) (i:=i)
  let a := x (magnitude p i)
  let b := t (magnitude p i)
  change (c i).1 (f (b⁻¹)*z) + (c i).2 (f (a*b⁻¹)*z) - (c i).2 (f (b⁻¹)*z) -
    ∑ j ∈ range (magnitude p i), (c i).1 (f (a^j)*z) = _
  simp only [map_mul,map_inv,map_pow,mul_assoc]
  rfl

end NonNormalTower.Ordinary
