module

public import Proofs.Profiles
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace DenseSpectrum

noncomputable section

def exponent : Base →* Z where
  toFun g := FreeGroup.lift (fun _ => T) g.left
  map_one' := map_one _
  map_mul' g h := by
    let L : FreeGroup Z →* Z := FreeGroup.lift (fun _ => T)
    have he : L.comp (act g.right) = L := FreeGroup.ext_hom _ _ (by simp [L])
    rw [mult_left,map_mul]
    exact congrArg (fun z => L g.left * z) (DFunLike.congr_fun he h.left)

def time : Base →* Z where
  toFun g := g.right
  map_one' := rfl
  map_mul' _ _ := rfl

theorem exponent_lamp : exponent lamp = T := FreeGroup.lift_apply_of
theorem exponent_step : exponent step = 1 := map_one (FreeGroup.lift (fun _ : Z => T))

theorem marker_exponent (n : ℕ) : exponent (marker n) = 1 := by
  simp [exponent,marker,pair]

def copy (b : Bool) : Base →* D := if b then i₁ else i₀

def primitiveAt (v : Profile) (b : Bool) : Base → ℝ :=
  if b then primitive v else (fun _ => 0)

theorem primitiveAt_spec (v : Profile) (b : Bool) (x y : Base) :
    witness v (copy b x) (copy b y) = δ (primitiveAt v b) x y := by
  cases b
  · simp [copy,primitiveAt,first_zero,δ]
  · exact last_primitive _ _ _

theorem primitiveAt_one (v : Profile) (b : Bool) : primitiveAt v b 1 = 0 := by
  classical
  cases b
  · rfl
  change primitive v 1 = 0
  rw [primitive_edge v edge.one_mem]
  change score (potential₂ v) 1 = 0
  simp [score,weight]

abbrev Slot := ZMod 13
def occupied : Finset Slot := {0,1,3,9}

def leftSlot (b : Bool) : Slot := if b then 3 else 0
def rightSlot (b : Bool) : Slot := if b then 9 else 1

/-- Distinct nonzero cyclic differences let two chosen shifts meet
the four-letter pattern together at exactly one coordinate. -/
theorem disjoint_shifts : ∀ (b : Bool) (i : Slot), i ≠ 0 →
    i + leftSlot b ∈ occupied → i + rightSlot b ∉ occupied := by decide

def owner (i : Slot) : Bool := decide (i = 3 ∨ i = 9)

def entry (i : Slot) : Base :=
  if i ∈ occupied then if i = 0 ∨ i = 3 then lamp else step else 1

def row (i : Slot) : D := copy (owner i) (entry i)

theorem row_empty {i : Slot} (h : i ∉ occupied) : row i = 1 := by simp [row,entry,h]

theorem row_lamp (b : Bool) : row (leftSlot b) = copy b lamp := by
  have ho : owner (leftSlot b) = b := by revert b;decide
  have he : entry (leftSlot b) = lamp := by
    have hh : leftSlot b ∈ occupied := by revert b;decide
    have ht : leftSlot b = 0 ∨ leftSlot b = 3 := by revert b;decide
    simp [entry,hh,ht]
  rw [row,ho,he]

theorem row_step (b : Bool) : row (rightSlot b) = copy b step := by
  have ho : owner (rightSlot b) = b := by revert b;decide
  have he : entry (rightSlot b) = step := by
    have hh : rightSlot b ∈ occupied := by revert b;decide
    have ht : ¬ (rightSlot b = 0 ∨ rightSlot b = 3) := by revert b;decide
    simp [entry,hh,ht]
  rw [row,ho,he]

def selector (b : Bool) (i : Slot) : Slot :=
  if i + leftSlot b ∈ occupied then i + leftSlot b else i + rightSlot b

def direction (b : Bool) (i : Slot) : Bool :=
  if i = 0 then b else owner (selector b i)

def coordinate (b : Bool) (i : Slot) : Base →* Base :=
  if i = 0 then MonoidHom.id _ else
    (zpowersHom Base (entry (selector b i))).comp
      (if i + leftSlot b ∈ occupied then exponent else time)

def sheet (b : Bool) (i : Slot) := (copy (direction b i)).comp (coordinate b i)

theorem coord_marker (b : Bool) (i : Slot) (hi : i ≠ 0) (n : ℕ) :
    coordinate b i (marker n) = 1 := by
  have hh : time (marker n) = 1 := rfl
  simp only [coordinate,hi,ite_false,MonoidHom.comp_apply]
  split <;> first | rw [marker_exponent,map_one] | rw [hh,map_one]

theorem sheet_lamp (b : Bool) (i : Slot) : sheet b i lamp = row (i + leftSlot b) := by
  by_cases hi : i = 0
  · simp [hi,sheet,direction,coordinate,row_lamp]
  have hh : time lamp = 1 := rfl
  by_cases hl : i + leftSlot b ∈ occupied
  · simp [sheet,direction,coordinate,selector,hi,hl,exponent_lamp,T,row]
  · simp [sheet,direction,coordinate,hi,hl,hh,row_empty hl]

theorem sheet_step (b : Bool) (i : Slot) : sheet b i step = row (i + rightSlot b) := by
  by_cases hi : i = 0
  · simp [hi,sheet,direction,coordinate,row_step]
  have hh : time step = T := rfl
  by_cases hl : i + leftSlot b ∈ occupied
  · simp [sheet,direction,coordinate,hi,hl,exponent_step,row_empty (disjoint_shifts b i hi hl)]
  · simp [sheet,direction,coordinate,selector,hi,hl,hh,T,row]

end
end DenseSpectrum
