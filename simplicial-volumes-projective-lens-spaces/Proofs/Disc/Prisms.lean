module

public import Proofs.Disc.LiftSimplex

/-! An explicit prism over each triangle, with the two ends identified. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {s : ℕ} [NeZero s]

abbrev Site (p : ℕ) := ZMod p × Fin 2

def slab (s : ℕ) [NeZero s] (e : n ≤ 4) (v : Fin n → Site p) :
    Sc A (Odd (p*s) 1) n :=
  cell (spun s e (Prod.fst ∘ v) (Prod.snd ∘ v))

def triSlab (s : ℕ) [NeZero s] (x y z : Site p) : Sc A (Odd (p*s) 1) 3 :=
  slab s (by decide : 3 ≤ 4) ![x,y,z]

def tetSlab (s : ℕ) [NeZero s] (x y z w : Site p) : Sc A (Odd (p*s) 1) 4 :=
  slab s le_rfl ![x,y,z,w]

lemma bd_slab (v : Fin 4 → Site p) :
    bd (slab (A:=A) s le_rfl v) =
      ∑ i : Fin 4, (-1:A)^i.val • slab s (by decide : 3 ≤ 4) (v ∘ i.succAbove) := by
  rw [slab,bd_cell]
  apply sum_congr rfl
  intro i _
  rw [spun_face]
  rfl

lemma bd_tetSlab (x y z w : Site p) :
    bd (tetSlab (A:=A) s x y z w) =
      triSlab s y z w - triSlab s x z w + triSlab s x y w - triSlab s x y z := by
  let v : Fin 4 → Site p := ![x,y,z,w]
  have e₀ : v ∘ (0:Fin 4).succAbove = ![y,z,w] := by funext i;fin_cases i <;> rfl
  have e₁ : v ∘ (1:Fin 4).succAbove = ![x,z,w] := by funext i;fin_cases i <;> rfl
  have e₂ : v ∘ (2:Fin 4).succAbove = ![x,y,w] := by funext i;fin_cases i <;> rfl
  have e₃ : v ∘ (3:Fin 4).succAbove = ![x,y,z] := by funext i;fin_cases i <;> rfl
  change bd (slab (A:=A) s le_rfl v) = _
  rw [bd_slab,Fin.sum_univ_four,e₀,e₁,e₂,e₃]
  norm_num [triSlab,sub_eq_add_neg]

def band (s : ℕ) [NeZero s] (x y : ZMod p) : Sc A (Odd (p*s) 1) 3 :=
  triSlab s (x,0) (y,0) (y,1) - triSlab s (x,0) (x,1) (y,1)

def hopfPrism (s : ℕ) [NeZero s] (x y z : ZMod p) : Sc A (Odd (p*s) 1) 4 :=
  tetSlab s (x,0) (y,0) (z,0) (z,1) - tetSlab s (x,0) (y,0) (y,1) (z,1) +
    tetSlab s (x,0) (x,1) (y,1) (z,1)

lemma same_ends (x y z : ZMod p) :
    triSlab (A:=A) s (x,1) (y,1) (z,1) = triSlab s (x,0) (y,0) (z,0) := by
  have e (i : Fin 2) : Prod.fst ∘ (![ (x,i),(y,i),(z,i)] : Fin 3 → Site p) = ![x,y,z] := by
    funext j;fin_cases j <;> rfl
  have f (i : Fin 2) : Prod.snd ∘ (![ (x,i),(y,i),(z,i)] : Fin 3 → Site p) = fun _ => i := by
    funext j;fin_cases j <;> rfl
  unfold triSlab slab
  rw [e,e,f,f,spun_ends]

lemma bd_hopfPrism (x y z : ZMod p) :
    bd (hopfPrism (A:=A) s x y z) = band s y z - band s x z + band s x y := by
  unfold hopfPrism band
  rw [map_add,map_sub,bd_tetSlab,bd_tetSlab,bd_tetSlab,same_ends]
  abel

end CyclicBar.Geo
