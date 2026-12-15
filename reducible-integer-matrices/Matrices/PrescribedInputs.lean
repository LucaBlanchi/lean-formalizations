module

public import Matrices.PrescribedBands
public import Matrices.PrescribedAdaptedFlag

@[expose] public section

namespace Matrices.Prescribed.Factors
open Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {n r : ℕ} (F : Factors n r) (w : Columns n r) (T : ℝ)

abbrev Inputs := ↥(family .box T (fun A : Mat n => A.charpoly = F.poly ∧ F.profile A = w))

theorem inputs_card : Fintype.card (F.Inputs w T) = typeCount F w T :=
  Fintype.card_coe _

theorem inputs_prop (a : F.Inputs w T) :
    InRegion .box T a.val ∧ a.val.charpoly = F.poly ∧ F.profile a.val = w :=
  mem_family.mp a.property

variable {F w T}

theorem inputs_size (a : F.Inputs w T) : ∑ i,F.dims w i = n :=
  F.dims_sum (F.inputs_prop w T a).2.1 (F.inputs_prop w T a).2.2

def inputMatrix (a : F.Inputs w T) := reorderMat (F.dims w) (inputs_size a) a.val

def inputGL (a : F.Inputs w T) := adaptedGL (F.dims w) (inputs_size a)
  (F.adapted a.val (F.inputs_prop w T a).2.2 (F.inputs_prop w T a).2.1)

theorem inputMatrix_injective : Function.Injective (inputMatrix (F:=F) (w:=w) (T:=T)) :=
  fun a _ h => Subtype.ext (reorderMat_injective (F.dims w) (inputs_size a) h)

theorem inputMatrix_box (a : F.Inputs w T) : IntegerBox T (inputMatrix a) := by
  intro i j
  let e := blockEquiv (F.dims w) (inputs_size a)
  obtain ⟨z,h,hz⟩ := (F.inputs_prop w T a).1.1 (e i) (e j)
  exact ⟨z,h.symm,hz⟩

theorem input_rotate (a : F.Inputs w T) :
    rotate (F.dims w) (inputMatrix a) (inputGL a) =
      F.conjugated a.val (F.inputs_prop w T a).2.2 (F.inputs_prop w T a).2.1 :=
  adaptedGL_rotate _ _ _ _ _ (F.conjugated_apply _ _ _)

theorem input_data (a : F.Inputs w T) :
    BlockData (F.dims w) (rotate (F.dims w) (inputMatrix a) (inputGL a)) (F.standardBlock w) := by
  rw [input_rotate]
  exact ⟨fun i j h => F.conjugated_triangular _ _ _ j i h,F.conjugated_diag _ _ _⟩

theorem input_bound (n : ℕ) :
    ∃ c : ℕ, ∀ {r : ℕ} (F : Factors n r) (w : Columns n r) {T : ℝ},
      2 ≤ T → ∀ a : F.Inputs w T,
      BoundedWindow (F.dims w) n (detCost n * T^c) (inputGL a) := by
  obtain ⟨c,hc⟩ := flag_height n
  refine ⟨c,fun {r} F w {T} ht a => bounded_of_controlled _ ?_ (inputs_size a)⟩
  intro l
  obtain ⟨hA,ha,hw⟩ := F.inputs_prop w T a
  unfold inputGL
  rw [adaptedGL_flag _ (inputs_size a) (F.adapted a.val hw ha)
    (fun s => F.flag a.val (cut w s)) (F.adapted_flag a.val hw ha)]
  exact hc F ha ht hA _ (cut_le w ha hw l)

end
end Matrices.Prescribed.Factors
