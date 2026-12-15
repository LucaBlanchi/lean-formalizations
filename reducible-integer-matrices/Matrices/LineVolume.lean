module

public import Matrices.PlaneSectionLimit
public import Matrices.PrimitiveLineHeight

@[expose] public section


namespace Matrices
open Matrix Submodule
noncomputable section

def lineLevel (n : ℕ) (i : Fin n) : Fin 2 := if i.val = 0 then 0 else 1

def lineVolume {n : ℕ} (b : Body) (v : Fin n → ℤ) :=
  sectionVolume (lineLevel n) b (euclideanSpan (integerLine v))

theorem lineLevel_zero {n : ℕ} (hn : 0 < n) :
    {j | lineLevel n j = 0} = ({⟨0,hn⟩} : Set (Fin n)) := by
  ext i
  simp [lineLevel,Fin.ext_iff]

end
end Matrices
