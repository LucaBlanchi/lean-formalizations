module
public import Proofs.Transport.Cells

@[expose] public noncomputable section
namespace JSJLocal.Transport
open Function Finset Filter
open scoped Classical

open Convexity
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}

theorem outer (H : Hom Z 3) (i : Fin 4) (j : Fin 5) (k : Fin 4) (l : Fin 3)
    (ht : ∀ a, splitAt i (j.succAbove a) = splitAt l a)
    (hp : ∀ a, i.predAbove (j.succAbove a) = k.succAbove (l.predAbove a)) :
    face (cell H i) j = cell (side H k) l := by
  apply ContinuousMap.ext
  intro x
  change H (StdSimplex.equivIcc ((x.map j.succAbove).map (splitAt i)),
    (x.map j.succAbove).map i.predAbove) = H (StdSimplex.equivIcc (x.map (splitAt l)),
      (x.map l.predAbove).map k.succAbove)
  simp only [StdSimplex.map_map, ht, hp]

theorem innerSide (H : Hom Z 3) (i k : Fin 4) (j : Fin 5)
    (ht : ∀ a, splitAt i (j.succAbove a) = splitAt k (j.succAbove a))
    (hp : ∀ a, i.predAbove (j.succAbove a) = k.predAbove (j.succAbove a)) :
    face (cell H i) j = face (cell H k) j := by
  apply ContinuousMap.ext
  intro x
  change H (StdSimplex.equivIcc ((x.map j.succAbove).map (splitAt i)),
    (x.map j.succAbove).map i.predAbove) = H (StdSimplex.equivIcc
      ((x.map j.succAbove).map (splitAt k)), (x.map j.succAbove).map k.predAbove)
  simp only [StdSimplex.map_map, ht, hp]

theorem endSide (H : Hom Z 3) (i : Fin 4) (j : Fin 5) (b : Fin 2)
    (ht : ∀ a, splitAt i (j.succAbove a) = b)
    (hp : ∀ a, i.predAbove (j.succAbove a) = id a) :
    face (cell H i) j = atTime H (StdSimplex.equivIcc (.single b)) := by
  apply ContinuousMap.ext
  intro x
  change H (StdSimplex.equivIcc ((x.map j.succAbove).map (splitAt i)),
    (x.map j.succAbove).map i.predAbove) = H (_,x)
  rw [StdSimplex.map_map, StdSimplex.map_map, funext ht, funext hp,
    StdSimplex.map_const, StdSimplex.map_id]

end JSJLocal.Transport
