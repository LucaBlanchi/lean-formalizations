module

public import Proofs.Cross.Central
public import Proofs.Cross.Closed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Euclidean charts for the product of lens spaces. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}
variable (d : Fin (k+1)) (v : ℂ) (hv : v ≠ 0)


def normal (hv : v ≠ 0) (y : LocalSpace k) : Sphere (2*k+2) :=
  ⟨_,unit_mem (affine_fits d v y) (affine_ne d v hv y)⟩

lemma normal_pos (y : LocalSpace k) :
    0 < ((normal d v hv y).val d / v).re := by
  have t := Real.sqrt_pos.mpr (square_pos (affine_fits d v y) (affine_ne d v hv y))
  simp [normal,unit,Complex.real_smul,mul_div_assoc,affine_main,hv,t]

lemma normal_cont : Continuous (normal d v hv) := by
  apply Continuous.subtype_mk
  rw [←continuousOn_univ]
  exact (unit_cont _).comp (affine_cont d v).continuousOn
    (fun y _ => ⟨affine_fits d v y,affine_ne d v hv y⟩)

def hemisphere (hv : v ≠ 0) : OpenPartialHomeomorph (Sphere (2*k+2)) (LocalSpace k) where
  source := {x | 0 < (x.val d / v).re}
  target := Set.univ
  toFun x := slope d v x.val
  invFun := normal d v hv
  map_source' _ _ := Set.mem_univ _
  map_target' y _ := normal_pos d v hv y
  left_inv' x hx := by
    change 0 < (x.val d / v).re at hx
    apply Subtype.ext
    change unit _ _ = _
    rw [affine_slope d v hv x.property.1 hx,unit,square_smul,x.property.2,mul_one,
      Real.sqrt_sq (inv_pos.mpr hx).le,inv_inv,smul_inv_smul₀ hx.ne']
  right_inv' y _ := by
    have t := Real.sqrt_pos.mpr (square_pos (affine_fits d v y) (affine_ne d v hv y))
    exact (slope_smul d v _ (inv_ne_zero t.ne')).trans (slope_affine d v hv y)
  continuousOn_toFun := by
    unfold slope
    have q : ∀ i : Fin (k+1), Continuous (fun x : Sphere (2*k+2) => x.val i) :=
      fun i => (continuous_apply i.val).comp continuous_subtype_val
    have t := (q d).div_const v
    apply ContinuousOn.prodMk
    · exact ContinuousOn.div (Complex.continuous_im.comp t).continuousOn (Complex.continuous_re.comp t).continuousOn (fun x hx =>
        (show 0 < (x.val d / v).re from hx).ne')
    apply continuousOn_pi.mpr
    intro j
    exact ContinuousOn.div (q _).continuousOn (Complex.continuous_ofReal.comp (Complex.continuous_re.comp t)).continuousOn (fun x hx =>
      Complex.ofReal_ne_zero.mpr (show 0 < (x.val d / v).re from hx).ne')
  continuousOn_invFun := (normal_cont d v hv).continuousOn
  open_source := by
    have q : Continuous (fun x : Sphere (2*k+2) => x.val d) :=
      (continuous_apply d.val).comp continuous_subtype_val
    exact isOpen_lt continuous_const (Complex.continuous_re.comp (q.div_const v))
  open_target := isOpen_univ


lemma local_odd (x : Odd r k) :
    ∃ e : OpenPartialHomeomorph (Odd r k) (LocalSpace k), x ∈ e.source := by
  let h := allowed_odd k r
  obtain ⟨y,rfl⟩ := πL_surj h x
  obtain ⟨e,he,t⟩ := (cover h).isLocalHomeomorph y
  obtain ⟨i,p,q⟩ := exists_coord y
  let u := hemisphere (k:=k) ⟨i,by omega⟩ _ q
  refine ⟨e.symm.trans u,?_⟩
  rw [t]
  refine ⟨e.map_source he,?_⟩
  change e.symm (e y) ∈ u.source
  rw [e.left_inv he]
  change 0 < (y.val i / y.val i).re
  simp [q]

def ClosedPair (r k s j : ℕ) [NeZero r] [NeZero s] :=
  CompactSpace (PairLens r k s j) ∧ ConnectedSpace (PairLens r k s j) ∧
  T2Space (PairLens r k s j) ∧
  ∀ x : PairLens r k s j, ∃ E : OpenPartialHomeomorph (PairLens r k s j)
    (Fin (pairDim k j) → ℝ), x ∈ E.source


lemma closed_pair (r k s j : ℕ) [NeZero r] [NeZero s] : ClosedPair r k s j := by
  let := lens_connected r k
  let := lens_connected s j
  let := lens_t2 r k
  let := lens_t2 s j
  let := lens_compact r k
  let := lens_compact s j
  refine ⟨inferInstance,inferInstance,inferInstance,fun x => ?_⟩
  obtain ⟨e,a⟩ := local_odd x.1
  obtain ⟨f,b⟩ := local_odd x.2
  have p : Module.finrank ℝ (LocalSpace k × LocalSpace j) =
      Module.finrank ℝ (Fin (pairDim k j) → ℝ) := by
    rw [Module.finrank_fin_fun]
    simp [LocalSpace,Module.finrank_prod,Module.finrank_pi_fintype,pairDim]
    omega
  let g := (ContinuousLinearEquiv.ofFinrankEq p).toHomeomorph
  exact ⟨(e.prod f).trans g.toOpenPartialHomeomorph,⟨a,b⟩,Set.mem_univ _⟩

end CyclicBar.Geo
