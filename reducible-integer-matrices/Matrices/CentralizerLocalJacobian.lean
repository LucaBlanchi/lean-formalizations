module

public import Matrices.AdelicAdditiveShear
public import Matrices.AdelicAdditiveTranspose
public import Matrices.LocalNormalizedHaar
public import Matrices.FiniteResidueProbability

@[expose] public section

namespace Matrices
open Matrix MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [SecondCountableTopology F] [LocallyCompactSpace F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (O : Set F) (hO : ν O = 1) {n : ℕ}

local instance centralizer_matrix_sc (n : ℕ) :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))

local instance centralizer_matrix_lc (n : ℕ) :
    LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))

local instance centralizer_matrix_borel (n : ℕ) :
    BorelSpace (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → F))

abbrev centralizerGrid (n : ℕ) : Measure (Matrix (Fin n) (Fin n) F) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => ν))

instance centralizerGrid_haar (n : ℕ) : (centralizerGrid ν n).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure (α:=fun _ : Fin n => Fin n → F) (fun _ => Measure.pi (fun _ => ν))

def centralizerCube (n : ℕ) : Set (Matrix (Fin n) (Fin n) F) :=
  {M | ∀ i j, M i j ∈ O}

include hO in
omit [BorelSpace F] in
theorem centralizerGrid_cube (n : ℕ) : centralizerGrid ν n (centralizerCube O n) = 1 := by
  have he : centralizerCube O n =
      (Set.pi univ (fun _ : Fin n => Set.pi univ (fun _ : Fin n => O)) : Set (Fin n → Fin n → F)) := by
    ext x; exact ⟨fun h i _ j _ => h i j,fun h i j => h i (mem_univ _) j (mem_univ _)⟩
  rw [he]
  change (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => ν)))
    (Set.pi univ (fun _ : Fin n => Set.pi univ (fun _ : Fin n => O))) = 1
  simp [Measure.pi_pi,hO]

def centralizerLeft (g : GL (Fin n) F) :
    Matrix (Fin n) (Fin n) F ≃+ Matrix (Fin n) (Fin n) F where
  toFun x := g.val * x
  invFun x := g.inv * x
  left_inv x := by dsimp only; rw [←mul_assoc,g.inv_val,one_mul]
  right_inv x := by dsimp only; rw [←mul_assoc,g.val_inv,one_mul]
  map_add' _ _ := mul_add ..

def centralizerJac (g : GL (Fin n) F) : ℝ≥0∞ :=
  centralizerGrid ν n (centralizerLeft g '' centralizerCube O n)

include hO

theorem centralizerJac_scale (g : GL (Fin n) F) (S : Set (Matrix (Fin n) (Fin n) F)) :
    centralizerGrid ν n (centralizerLeft g '' S) = centralizerJac ν O g * centralizerGrid ν n S :=
  additive_image_scale _ (centralizerGrid_cube ν O hO n) (centralizerLeft g)
    (continuous_const.mul continuous_id) (continuous_const.mul continuous_id) S

theorem centralizerJac_mul (g h : GL (Fin n) F) :
    centralizerJac ν O (g*h) = centralizerJac ν O g * centralizerJac ν O h := by
  have he : ⇑(centralizerLeft (g*h)) = centralizerLeft g ∘ centralizerLeft h := by
    funext x; exact mul_assoc g.val h.val x
  rw [centralizerJac,he,Set.image_comp,centralizerJac_scale ν O hO]
  rfl

omit [BorelSpace F] in
theorem centralizerJac_one :
    centralizerJac ν O (1 : GL (Fin n) F) = 1 := by
  have he : ⇑(centralizerLeft (1 : GL (Fin n) F)) = id := funext fun _ => one_mul _
  rw [centralizerJac,he,Set.image_id,centralizerGrid_cube ν O hO]

def centralizerJacHom (n : ℕ) : GL (Fin n) F →* ℝ where
  toFun g := (centralizerJac ν O g).toReal
  map_one' := by rw [centralizerJac_one ν O hO,ENNReal.toReal_one]
  map_mul' _ _ := by rw [centralizerJac_mul ν O hO,ENNReal.toReal_mul]

end
end Matrices
namespace Matrices
open Matrix MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [SecondCountableTopology F] [LocallyCompactSpace F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (O : Set F) (hO : ν O = 1) {n : ℕ}

include hO

theorem centralizerJac_nonzero (g : GL (Fin n) F) : centralizerJac ν O g ≠ 0 := by
  intro h
  have hh := centralizerJac_mul ν O hO g g⁻¹
  rw [mul_inv_cancel,centralizerJac_one ν O hO,h,zero_mul] at hh
  exact one_ne_zero hh

theorem centralizerJac_finite (g : GL (Fin n) F) : centralizerJac ν O g ≠ ∞ := by
  intro h
  have hh := centralizerJac_mul ν O hO g g⁻¹
  rw [mul_inv_cancel,centralizerJac_one ν O hO,h,ENNReal.top_mul
    (centralizerJac_nonzero ν O hO _)] at hh
  exact ENNReal.one_ne_top hh

theorem centralizerJac_positive (g : GL (Fin n) F) : 0 < centralizerJacHom ν O hO n g :=
  ENNReal.toReal_pos (centralizerJac_nonzero ν O hO _) (centralizerJac_finite ν O hO _)

theorem centralizerJac_diag (u : Fin n → Fˣ) :
    centralizerJacHom ν O hO n (additiveDiag u) =
      localScalarModule ν O hO (GeneralLinearGroup.det (additiveDiag u)) ^ n := by
  have hd : GeneralLinearGroup.det (additiveDiag u) = ∏ i, u i := by
    apply Units.ext
    change (diagonal (fun i => (u i).val)).det = _
    simp [det_diagonal]
  have hmap : ⇑(centralizerLeft (additiveDiag u)) =
      Pi.map (fun i => Pi.map (fun _ : Fin n => scalarAddEquiv (u i))) := by
    funext M
    ext i j
    change (diagonal (fun a => (u a).val) * M) i j = (u i).val * M i j
    rw [diagonal_mul]
  have he : centralizerCube O n =
      (Set.pi univ (fun _ : Fin n => Set.pi univ (fun _ : Fin n => O)) : Set (Fin n → Fin n → F)) := by
    ext x; exact ⟨fun h i _ j _ => h i j,fun h i j => h i (mem_univ _) j (mem_univ _)⟩
  change (centralizerGrid ν n (centralizerLeft (additiveDiag u) '' centralizerCube O n)).toReal = _
  rw [hd,map_prod,← Finset.prod_pow,hmap,he]
  change ((Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => ν)))
    (Pi.map (fun i => Pi.map (fun _ : Fin n => scalarAddEquiv (u i))) ''
      Set.pi univ (fun _ : Fin n => Set.pi univ (fun _ : Fin n => O)))).toReal = _
  simp only [Set.piMap_image_univ_pi,Measure.pi_pi,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,ENNReal.toReal_prod,ENNReal.toReal_pow]
  rfl
end
end Matrices

namespace Matrices
open Matrix MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [SecondCountableTopology F] [LocallyCompactSpace F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (O : Set F) (hO : ν O = 1) {n : ℕ}

include hO

theorem centralizerJac_formula (g : GL (Fin n) F) :
    centralizerJacHom ν O hO n g = localScalarModule ν O hO (GeneralLinearGroup.det g) ^ n := by
  let d : GL (Fin n) F →* ℝ := ((localScalarModule ν O hO).comp GeneralLinearGroup.det)^n
  let J := centralizerJacHom ν O hO n
  let S : Subgroup (GL (Fin n) F) := {
    carrier := {x | J x = d x}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq,map_mul] at *
      rw [ha,hb]
    inv_mem' := by
      intro a ha
      simp only [Set.mem_ofPred_eq] at *
      apply mul_left_cancel₀ (centralizerJac_positive ν O hO a).ne'
      rw [← map_mul,mul_inv_cancel,map_one,ha,← map_mul,mul_inv_cancel,map_one] }
  have hd : ∀ u, additiveDiag u ∈ S := by
    intro u
    change J (additiveDiag u) = d (additiveDiag u)
    simp only [d,MonoidHom.pow_apply,MonoidHom.comp_apply]
    exact centralizerJac_diag ν O hO u
  have ht : ∀ i j hij c, additiveShear i j hij c ∈ S := by
    intro i j hij c
    have hh : GeneralLinearGroup.det (additiveShear i j hij c) = 1 := by
      apply Units.ext
      exact det_transvection_of_ne i j hij c
    change J (additiveShear i j hij c) = d _
    simp only [d,MonoidHom.pow_apply,MonoidHom.comp_apply]
    rw [additiveShear_character J (centralizerJac_positive ν O hO),hh,map_one,one_pow]
  obtain ⟨x,hx,he⟩ := additiveLocal_lift (RingHom.id F) S
    (fun u hu => ⟨fun i => Units.mk0 _ (hu i),fun _ => rfl,hd _⟩)
    (fun i j hij c => ⟨c,rfl,ht i j hij c⟩) g.val (GeneralLinearGroup.det g).ne_zero
  have hj : x = g := Units.ext (Matrix.ext (fun i j => congrArg (fun M => M i j) he))
  subst x
  change J g = d g at hx
  simpa only [d,MonoidHom.pow_apply,MonoidHom.comp_apply] using hx
end
end Matrices
