module

public import Matrices.AdelicAdditiveColumn
public import Matrices.AdelicAdditiveSelect
public import Matrices.AdelicAdditivePivotMeasure
public import Matrices.AdelicAdditiveNonzero

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def additiveSection (a b : Fin n) (x : AdelicVector K n) : AdelicGL K n :=
  let c := additivePivotCoeff (x a) (x b)
  additiveSelect (additiveColumn a b x c (additiveInv (x a + c * x b)))

theorem additiveSection_ae (K : Type*) [Field K] [NumberField K]
    {a b : Fin n} (hab : a ≠ b) :
    ∀ᵐ x ∂adelicVectorHaar K n, (additiveSection a b x).val.det = 1 ∧
      ∀ i, (additiveSection a b x).val i a = x i := by
  have hc := finite_places_countable (𝓞 K) K
  filter_upwards [additivePrimitive_ae K hab,ae_all_iff.mpr (additiveFinite_nonzero a),
    ae_all_iff.mpr (additiveInfinite_nonzero a)] with x hp hf hi
  let c := additivePivotCoeff (x a) (x b)
  let t := x a + c * x b
  have hu : IsUnit t := additivePivot_unit _ _ hi hf hp
  have hh : t * additiveInv t = 1 :=
    (congrArg (fun z => z * additiveInv t) (additiveSelect_val hu)).symm.trans (additiveSelect t).val_inv
  have hd := additiveColumn_det hab x c (additiveInv t) hh
  have he : (additiveSection a b x).val = additiveColumn a b x c (additiveInv t) :=
    additiveSelect_val ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hd];exact isUnit_one))
  rw [he]
  exact ⟨hd,additiveColumn_first hab _ _ _⟩

theorem additiveColumn_continuous (a b : Fin n) :
    Continuous (fun z : AdelicVector K n × AdeleRing (𝓞 K) K × AdeleRing (𝓞 K) K =>
      additiveColumn a b z.1 z.2.1 z.2.2) := by
  have ht : Continuous (transvection a b (R:=AdeleRing (𝓞 K) K)) := by
    apply continuous_matrix
    intro i j
    simp only [transvection,Matrix.add_apply,single_apply]
    split <;> fun_prop
  refine ((ht.comp continuous_snd.fst.neg).matrix_mul
    (continuous_const.matrix_updateCol a ((ht.comp continuous_snd.fst).matrix_mulVec
      continuous_fst))).matrix_mul (Continuous.matrix_diagonal ?_)
  apply continuous_pi
  intro i
  
  split <;> fun_prop

theorem additiveColumn_select_measurable (a b : Fin n) :
    Measurable (fun z : AdelicVector K n × AdeleRing (𝓞 K) K × AdeleRing (𝓞 K) K =>
      additiveSelect (additiveColumn a b z.1 z.2.1 z.2.2)) := by
  let : MeasurableSpace (MatrixAdeles K n) := borel _
  have : BorelSpace (MatrixAdeles K n) := ⟨rfl⟩
  have he : Measurable (additiveSelect (M:=MatrixAdeles K n)) :=
    additiveSelectGL_measurable
  exact he.comp (additiveColumn_continuous (K:=K) a b).measurable

def additiveSectionData (a b : Fin n) (x : AdelicVector K n) :
    AdelicVector K n × AdeleRing (𝓞 K) K × AdeleRing (𝓞 K) K :=
  let c := additivePivotCoeff (x a) (x b)
  (x,c,additiveInv (x a + c * x b))

theorem additiveSectionData_measurable (a b : Fin n) :
    Measurable (additiveSectionData (K:=K) a b) := by
  let c (x : AdelicVector K n) := additivePivotCoeff (x a) (x b)
  have hc : Measurable c := additivePivotCoeff_measurable (K:=K) a b
  have ha : Measurable (fun x : AdelicVector K n => x a) := measurable_pi_apply a
  have hb : Measurable (fun x : AdelicVector K n => x b) := measurable_pi_apply b
  let t (x : AdelicVector K n) := additiveInv (x a + c x * x b)
  have ht : Measurable t := additiveInv_measurable.comp (ha.add (hc.mul hb))
  have hz : Measurable (fun x : AdelicVector K n => (x,c x,t x)) :=
    measurable_id.prodMk (hc.prodMk ht)
  exact hz

theorem additiveSection_measurable (a b : Fin n) :
    Measurable (additiveSection (K:=K) a b) := by
  let f (z : AdelicVector K n × AdeleRing (𝓞 K) K × AdeleRing (𝓞 K) K) :=
    additiveSelect (additiveColumn a b z.1 z.2.1 z.2.2)
  have he : additiveSection (K:=K) a b = f ∘ additiveSectionData a b := rfl
  rw [he]
  exact Measurable.comp (additiveColumn_select_measurable a b)
    (additiveSectionData_measurable a b)

end
end Matrices
