module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Matrices.BinaryConvolution
public import Matrices.BinarySummands
public import Matrices.CoprimeFlagHeight
public import Matrices.KernelImageProduct
public import Matrices.LowHeightDecay
public import Matrices.Patterns
public import Matrices.ProjectedHeight
public import Matrices.RationalHeightLower

@[expose] public section


namespace Matrices
open Module Submodule Matrix

theorem integral_pairing_covolume {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L M : Submodule ℤ E) [DiscreteTopology L] [DiscreteTopology M]
    [IsZLattice ℝ L] [IsZLattice ℝ M]
    (hi : ∀ x ∈ L, ∀ y ∈ M, ∃ z : ℤ, inner ℝ x y = z) :
    1 ≤ ZLattice.covolume L * ZLattice.covolume M := by
  let k := finrank ℝ E
  obtain ⟨v,w,u,h,hv,hs⟩ := exists_reduced_frame L IsZLattice.span_top (rfl : finrank ℝ E = k)
  obtain ⟨v',w',u',h',hv',hs'⟩ := exists_reduced_frame M IsZLattice.span_top (rfl : finrank ℝ E = k)
  have he (i j) := hi (v i) (hs ▸ subset_span (Set.mem_range_self i)) (v' j)
    (hs' ▸ subset_span (Set.mem_range_self j))
  choose z hz using he
  let b := stdOrthonormalBasis ℝ E
  let X : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => b.repr (v j) i
  let Y : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => b.repr (v' j) i
  let Z : Matrix (Fin k) (Fin k) ℤ := Matrix.of z
  have hZ : Z.map (Int.cast : ℤ → ℝ) = Xᴴ * Y := by
    ext i j
    simp [X,Y,Z,Matrix.mul_apply,b.repr_apply_apply]
    rw [← hz, ← b.sum_inner_mul_inner (v i) (v' j)]
    exact Finset.sum_congr rfl fun p _ => by rw [real_inner_comm (v i)]
  have hX : (gram ℝ v).det = X.det^2 := by
    rw [gram_eq_conjTranspose_mul b,det_mul,det_conjTranspose,star_trivial,sq]
  have hY : (gram ℝ v').det = Y.det^2 := by
    rw [gram_eq_conjTranspose_mul b,det_mul,det_conjTranspose,star_trivial,sq]
  have hsq : (ZLattice.covolume L * ZLattice.covolume M)^2 = (Z.det:ℝ)^2 := by
    rw [mul_pow,h.covolume_eq hv rfl hs,h'.covolume_eq hv' rfl hs',← h.det_gram rfl,
      ← h'.det_gram rfl,hX,hY,Int.cast_det,hZ,det_mul,det_conjTranspose,star_trivial,mul_pow]
  have hp := mul_pos (ZLattice.covolume_pos L MeasureTheory.volume)
    (ZLattice.covolume_pos M MeasureTheory.volume)
  have hn : (0:ℤ) < Z.det^2 := by
    exact_mod_cast (show (0:ℝ) < (Z.det:ℝ)^2 by rw [← hsq]; exact pow_pos hp _)
  apply le_of_sq_le_sq _ hp.le
  rw [hsq,one_pow]
  exact_mod_cast (show (1:ℤ) ≤ Z.det^2 from hn)

variable {n : ℕ}

theorem projection_integral_pairing (P : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∀ x ∈ (euclideanIntegerLattice n).comap (P.subtype.restrictScalars ℤ),
    ∀ y ∈ (euclideanIntegerLattice n).map (P.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ),
    ∃ z : ℤ, inner ℝ x y = z := by
  rintro x hx _ ⟨w,hw,rfl⟩
  obtain ⟨a,ha⟩ := mem_realIntegerLattice.mp
    (show euclideanCoordinates n x.val ∈ realIntegerLattice n from hx)
  obtain ⟨b,hb⟩ := mem_realIntegerLattice.mp
    (show euclideanCoordinates n w ∈ realIntegerLattice n from hw)
  have hx' (i) : x.val i = (a i:ℝ) := (congrFun ha i).symm.trans (castRealVec_apply a i)
  have hw' (i) : w i = (b i:ℝ) := (congrFun hb i).symm.trans (castRealVec_apply b i)
  refine ⟨∑ i, b i * a i,?_⟩
  change inner ℝ x (P.orthogonalProjectionOnto w) = _
  rw [P.inner_orthogonalProjectionOnto_eq_of_mem_left,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,hx',hw']

theorem rationalHeight_orthogonal_le {P Q : Submodule ℚ (Fin n → ℚ)}
    (h : euclideanSpan Q = (euclideanSpan P)ᗮ) :
    rationalHeight P ≤ rationalHeight Q := by
  let S := (euclideanSpan P)ᗮ
  let L := (euclideanIntegerLattice n).comap (S.subtype.restrictScalars ℤ)
  have hl : ZLattice.covolume L = rationalHeight Q := by
    unfold L S
    rw [← h]
    rfl
  let _ : DiscreteTopology L := by
    unfold L S
    rw [← h]
    exact euclideanSection_discrete Q
  let _ : IsZLattice ℝ L := by
    constructor
    unfold L S
    rw [← h]
    exact euclideanSection_span Q
  have hh := integral_pairing_covolume L (projectedLattice P) (projection_integral_pairing S)
  rw [hl,projectedLattice_covolume,← div_eq_mul_inv,le_div_iff₀ (rationalHeight_pos P),one_mul] at hh
  exact hh

theorem rationalHeight_orthogonal {P Q : Submodule ℚ (Fin n → ℚ)}
    (h : euclideanSpan Q = (euclideanSpan P)ᗮ) :
    rationalHeight Q = rationalHeight P :=
  le_antisymm (rationalHeight_orthogonal_le (by rw [h,orthogonal_orthogonal])) (rationalHeight_orthogonal_le h)

end Matrices

namespace Matrices
open Matrix Polynomial Module Submodule
variable {n : ℕ}

theorem rational_orthogonal_le {P Q : Submodule ℚ (Fin n → ℚ)}
    (h : ∀ x ∈ P, ∀ y ∈ Q, x ⬝ᵥ y = 0) :
    euclideanSpan Q ≤ (euclideanSpan P)ᗮ := by
  intro y hy
  rw [Submodule.mem_orthogonal]
  intro x hx
  let e := (euclideanCoordinates n).symm
  have hx' : euclideanCoordinates n x ∈ realSpan P := hx
  have hy' : euclideanCoordinates n y ∈ realSpan Q := hy
  have hh (u) (hu : u ∈ realSpan P) (v) (hv : v ∈ realSpan Q) :
      inner ℝ (e u) (e v) = 0 := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a,rfl⟩ := hu
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨b,rfl⟩ := hv
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        change rationalToReal n b.val ⬝ᵥ star (rationalToReal n a.val) = 0
        have h0 := h a.val a.property b.val b.property
        rw [dotProduct_comm] at h0
        simpa [rationalToReal,dotProduct] using congrArg (Rat.cast : ℚ → ℝ) h0
      | zero => simp
      | add _ _ _ _ ih ih' => simp [inner_add_right,ih,ih']
      | smul _ _ _ ih => simp [inner_smul_right,ih]
    | zero => simp
    | add _ _ _ _ ih ih' => simp [inner_add_left,ih,ih']
    | smul _ _ _ ih => simp [inner_smul_left,ih]
  simpa [e] using hh _ hx' _ hy'

theorem aeval_transpose_pair (A : Matrix (Fin n) (Fin n) ℚ) (p : ℚ[X]) (x y : Fin n → ℚ) :
    x ⬝ᵥ (aeval Aᵀ.toLin' p) y = y ⬝ᵥ (aeval A.toLin' p) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [dotProduct_add,hp,hq]
  | monomial m a =>
    simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      LinearMap.smul_apply,dotProduct_smul]
    have hpow (M : Matrix (Fin n) (Fin n) ℚ) :
        M.toLin'^m = (M^m).toLin' := by
      induction m with
      | zero => simp; rfl
      | succ _ ih => rw [pow_succ,pow_succ,ih,Matrix.toLin'_mul]; rfl
    rw [hpow,hpow,← Matrix.transpose_pow,Matrix.toLin'_apply,Matrix.toLin'_apply,
      Matrix.dotProduct_transpose_mulVec]

theorem complementary_transpose_span {A : Matrix (Fin n) (Fin n) ℚ} {f g : ℚ[X]}
    (hc : IsCoprime f g) (he : A.charpoly = f*g) :
    euclideanSpan (LinearMap.ker (aeval Aᵀ.toLin' f)) =
      (euclideanSpan (LinearMap.ker (aeval A.toLin' g)))ᗮ := by
  have h : A.toLin'.charpoly = f*g := (Matrix.charpoly_toLin' _).trans he
  have h' : Aᵀ.toLin'.charpoly = f*g := by rw [Matrix.charpoly_toLin',Matrix.charpoly_transpose,he]
  have ha : aeval A.toLin' (g*f) = 0 := by
    rw [mul_comm,← h,LinearMap.aeval_self_charpoly]
  refine Submodule.eq_of_le_of_finrank_le (rational_orthogonal_le ?_) ?_
  · intro x hx y hy
    rw [primary_kernel_eq_range hc.symm ha] at hx
    obtain ⟨v,rfl⟩ := hx
    rw [dotProduct_comm,← aeval_transpose_pair,LinearMap.mem_ker.mp hy,dotProduct_zero]
  · have hh := Submodule.finrank_add_finrank_orthogonal
      (euclideanSpan (LinearMap.ker (aeval A.toLin' g)))
    have hd := Submodule.finrank_add_eq_of_isCompl (primary_kernels_isCompl hc.symm ha)
    simp only [euclideanSpan_finrank,finrank_euclideanSpace,Fintype.card_fin] at hh
    simp only [Module.finrank_pi,Fintype.card_fin] at hd
    rw [euclideanSpan_finrank,primary_kernel_finrank hc h']
    rw [primary_kernel_finrank hc h] at hd
    omega

theorem complementary_transpose_height {A : Matrix (Fin n) (Fin n) ℚ} {f g : ℚ[X]}
    (hc : IsCoprime f g) (he : A.charpoly = f*g) :
    rationalHeight (LinearMap.ker (aeval Aᵀ.toLin' f)) =
      rationalHeight (LinearMap.ker (aeval A.toLin' g)) :=
  rationalHeight_orthogonal (complementary_transpose_span hc he)

end Matrices

namespace Matrices
open Matrix Polynomial Module Finset
noncomputable section

def quadraticPlaneCount (l : ℕ) (b : Body) (T : ℝ) (W : RationalPlane (2+l)) :=
  (family b T (fun A : Mat (2+l) => HasPattern ![2,l] A.charpoly true ∧
    ∀ x ∈ W.val, A *ᵥ x ∈ W.val)).card

def quadraticIncidenceCount (l : ℕ) (b : Body) (T X : ℝ) :=
  ∑ W ∈ rationalPlanes (2+l) X, quadraticPlaneCount l b T W

abbrev QuadraticPair (l : ℕ) := Mat (2+l) × Submodule ℚ (Fin (2+l) → ℚ)

def invariantPlanes {n : ℕ} (A : Mat n) :=
  {W : Submodule ℚ (Fin n → ℚ) | finrank ℚ W = 2 ∧ ∀ x ∈ W, A *ᵥ x ∈ W}

def quadraticMultiplicity (l : ℕ) := if l = 2 then 2 else 1

variable {l : ℕ}

theorem quadratic_factors {p : ℚ[X]} (h : HasPattern ![2,l] p true) :
    ∃ f g : ℚ[X], f.Monic ∧ g.Monic ∧ Irreducible f ∧ Irreducible g ∧
      IsCoprime f g ∧ f.natDegree = 2 ∧ g.natDegree = l ∧ p = f*g := by
  obtain ⟨f,h,c,e⟩ := h
  exact ⟨f 0,f 1,(h 0).1,(h 1).1,(h 0).2.2 rfl,(h 1).2.2 rfl,c (by decide : (0 : Fin 2) ≠ 1),
    (h 0).2.1,(h 1).2.1,e.trans (Fin.prod_univ_two f)⟩

theorem quadratic_fiber_card (hl : 2 ≤ l) {A : Mat (2+l)}
    (hA : HasPattern ![2,l] A.charpoly true) :
    (invariantPlanes A).ncard = quadraticMultiplicity l := by
  obtain ⟨f,g,_,_,hf,hg,hc,hd,he,h⟩ := quadratic_factors hA
  have hh := binary_plane_count hf hg hc ((Matrix.charpoly_toLin' A).trans h) hd (hl.trans he.ge)
  rw [he] at hh
  exact hh

theorem quadratic_fiber_finite (hl : 2 ≤ l) {A : Mat (2+l)}
    (hA : HasPattern ![2,l] A.charpoly true) : (invariantPlanes A).Finite := by
  apply Set.finite_of_ncard_pos
  rw [quadratic_fiber_card hl hA,quadraticMultiplicity]
  split <;> decide

def quadraticMatrices (l : ℕ) (b : Body) (T : ℝ) :=
  family b T (fun A : Mat (2+l) => HasPattern ![2,l] A.charpoly true)

def quadraticFiber (hl : 2 ≤ l) {b : Body} {T : ℝ} (A : quadraticMatrices l b T) :=
  (quadratic_fiber_finite hl (mem_family.mp A.property).2).toFinset.map
    (Function.Embedding.sectR A.val (Submodule ℚ (Fin (2+l) → ℚ)))

open scoped Classical in
def quadraticIncidences (hl : 2 ≤ l) (b : Body) (T : ℝ) : Finset (QuadraticPair l) :=
  (quadraticMatrices l b T).attach.biUnion (quadraticFiber hl)

theorem mem_quadraticFiber (hl : 2 ≤ l) {b : Body} {T : ℝ} (A : quadraticMatrices l b T)
    (p : QuadraticPair l) :
    p ∈ quadraticFiber hl A ↔ p.1 = A.val ∧ p.2 ∈ invariantPlanes A.val := by
  rw [quadraticFiber,mem_map]
  constructor
  · rintro ⟨W,hW,rfl⟩
    exact ⟨rfl,(Set.Finite.mem_toFinset _).mp hW⟩
  · rintro ⟨hp,hw⟩
    exact ⟨p.2,(Set.Finite.mem_toFinset _).mpr hw,Prod.ext hp.symm rfl⟩

@[simp] theorem mem_quadraticIncidences (hl : 2 ≤ l) {b : Body} {T : ℝ}
    {p : QuadraticPair l} :
    p ∈ quadraticIncidences hl b T ↔ InRegion b T p.1 ∧ HasPattern ![2,l] p.1.charpoly true ∧
      p.2 ∈ invariantPlanes p.1 := by
  classical
  rw [quadraticIncidences,mem_biUnion]
  constructor
  · rintro ⟨A,_,hA⟩
    obtain ⟨he,hp⟩ := (mem_quadraticFiber hl A p).mp hA
    rw [he]
    exact ⟨(mem_family.mp A.property).1,(mem_family.mp A.property).2,hp⟩
  · rintro ⟨ha,hb,hp⟩
    let A : quadraticMatrices l b T := ⟨p.1,mem_family.mpr ⟨ha,hb⟩⟩
    exact ⟨A,mem_attach _ _,(mem_quadraticFiber hl A p).mpr ⟨rfl,hp⟩⟩

theorem quadraticIncidences_card (hl : 2 ≤ l) (b : Body) (T : ℝ) :
    (quadraticIncidences hl b T).card = patternCount (2+l) ![2,l] b T true * quadraticMultiplicity l := by
  classical
  rw [quadraticIncidences,card_biUnion]
  · have hh (A : quadraticMatrices l b T) :
        (quadraticFiber hl A).card = quadraticMultiplicity l := by
      rw [quadraticFiber,card_map,← Set.ncard_eq_toFinset_card _ (quadratic_fiber_finite hl (mem_family.mp A.property).2)]
      exact quadratic_fiber_card hl (mem_family.mp A.property).2
    simp only [hh,sum_const,card_attach,smul_eq_mul]
    rfl
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hij (Subtype.ext (((mem_quadraticFiber hl i p).mp hp).1.symm.trans
      ((mem_quadraticFiber hl j p).mp hq).1))

end
end Matrices

namespace Matrices
open Matrix Polynomial Module Finset
noncomputable section
variable {l : ℕ}

theorem quadraticIncidenceCount_eq (hl : 2 ≤ l) (b : Body) (T X : ℝ) :
    quadraticIncidenceCount l b T X =
      ((quadraticIncidences hl b T).filter fun p => rationalHeight p.2 ≤ X).card := by
  classical
  let F (W : RationalPlane (2+l)) := (family b T
    (fun A : Mat (2+l) => HasPattern ![2,l] A.charpoly true ∧
      ∀ x ∈ W.val, A *ᵥ x ∈ W.val)).map (Function.Embedding.sectL (Mat (2+l)) W.val)
  have he (W : RationalPlane (2+l)) (p : QuadraticPair l) :
      p ∈ F W ↔ InRegion b T p.1 ∧ HasPattern ![2,l] p.1.charpoly true ∧
        (∀ x ∈ W.val, p.1 *ᵥ x ∈ W.val) ∧ W.val = p.2 := by
    unfold F
    rw [mem_map]
    constructor
    · rintro ⟨A,hA,rfl⟩
      obtain ⟨ha,hb,hc⟩ := mem_family.mp hA
      exact ⟨ha,hb,hc,rfl⟩
    · rintro ⟨hA,hp,hx,hW⟩
      exact ⟨p.1,mem_family.mpr ⟨hA,hp,hx⟩,Prod.ext rfl hW⟩
  have hs : ((quadraticIncidences hl b T).filter fun p => rationalHeight p.2 ≤ X) =
      (rationalPlanes (2+l) X).biUnion F := by
    ext p
    rw [mem_filter,mem_quadraticIncidences,mem_biUnion]
    constructor
    · rintro ⟨⟨hA,hp,hW,hI⟩,hx⟩
      let W : RationalPlane (2+l) := ⟨p.2,hW⟩
      exact ⟨W,mem_rationalPlanes.mpr hx,(he W p).mpr ⟨hA,hp,hI,rfl⟩⟩
    · rintro ⟨W,hw,hp⟩
      obtain ⟨hA,hp,hI,hh⟩ := (he W p).mp hp
      rw [← hh]
      exact ⟨⟨hA,hp,W.property,hI⟩,mem_rationalPlanes.mp hw⟩
  rw [hs,card_biUnion]
  · unfold quadraticIncidenceCount
    apply sum_congr rfl
    intro W _
    unfold F quadraticPlaneCount
    rw [card_map]
  · intro W _ V _ hw
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hw (Subtype.ext (((he W p).mp hp).2.2.2.trans ((he V p).mp hq).2.2.2.symm))

end
end Matrices

namespace Matrices
open Matrix Polynomial Module LinearMap
noncomputable section
variable {l : ℕ} {b : Body} {T : ℝ}

theorem InRegion.transpose {n : ℕ} {A : Mat n} (h : InRegion b T A) :
    InRegion b T Aᵀ := by
  refine ⟨fun i j => h.1 j i,fun hb => ?_⟩
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact h.2 hb

def quadraticPrimary (p : QuadraticPair l) (f g : ℚ[X]) :=
  f.Monic ∧ g.Monic ∧ Irreducible f ∧ Irreducible g ∧ IsCoprime f g ∧ f.natDegree = 2 ∧
  g.natDegree = l ∧ p.1.charpoly = f*g ∧ p.2 = ker (aeval p.1.toLin' f)

def transposePair (p : QuadraticPair l) (f : ℚ[X]) : QuadraticPair l :=
  (p.1ᵀ,ker (aeval p.1ᵀ.toLin' f))

theorem quadraticPrimary_exists (hl : 2 ≤ l) {p : QuadraticPair l}
    (hp : p ∈ quadraticIncidences hl b T) : ∃ f g, quadraticPrimary p f g := by
  obtain ⟨_,h,hp⟩ := (mem_quadraticIncidences hl).mp hp
  obtain ⟨f,g,hf,hg,hf',hg',hc,hd,he,h⟩ := quadratic_factors h
  have hh := binary_plane_iff hf' hg' hc ((Matrix.charpoly_toLin' p.1).trans h)
    hd (hl.trans he.ge) p.2
  rcases hh.mp hp with hf0|⟨he',hg0⟩
  · exact ⟨f,g,hf,hg,hf',hg',hc,hd,he,h,hf0⟩
  · exact ⟨g,f,hg,hf,hg',hf',hc.symm,he',hd.trans (he'.symm.trans he),h.trans (mul_comm ..),hg0⟩

theorem quadraticPrimary_transpose (hl : 2 ≤ l) {p : QuadraticPair l}
    (hp : p ∈ quadraticIncidences hl b T) {f g : ℚ[X]} (h : quadraticPrimary p f g) :
    transposePair p f ∈ quadraticIncidences hl b T := by
  obtain ⟨ha,hp,_⟩ := (mem_quadraticIncidences hl).mp hp
  obtain ⟨_,_,_,_,hc,hd,_,he,_⟩ := h
  have hh : p.1ᵀ.toLin'.charpoly = f*g := by rw [Matrix.charpoly_toLin',Matrix.charpoly_transpose,he]
  refine (mem_quadraticIncidences hl).mpr ⟨ha.transpose,?_,(primary_kernel_finrank hc hh).trans hd,
    maps_ker_aeval p.1ᵀ.toLin' f⟩
  simpa only [transposePair,Matrix.charpoly_transpose] using hp

theorem quadraticPrimary_height {p : QuadraticPair l} {f g : ℚ[X]}
    (h : quadraticPrimary p f g) :
    rationalHeight (transposePair p f).2 = rationalHeight (ker (aeval p.1.toLin' g)) :=
  complementary_transpose_height h.2.2.2.2.1 h.2.2.2.2.2.2.2.1

theorem quadraticPrimary_injective {p q : QuadraticPair l} {f g s t : ℚ[X]}
    (hp : quadraticPrimary p f g) (hq : quadraticPrimary q s t)
    (he : transposePair p f = transposePair q s) : p = q := by
  rcases p with ⟨A,W⟩
  rcases q with ⟨B,U⟩
  change (Aᵀ,ker (aeval Aᵀ.toLin' f)) = (Bᵀ,ker (aeval Bᵀ.toLin' s)) at he
  obtain ⟨h,hker⟩ := Prod.mk.inj he
  have hAB : A = B := by simpa using congrArg Matrix.transpose h
  subst B
  obtain ⟨_,_,hf,_,hc,hd,_,hh,hW⟩ := hp
  obtain ⟨_,_,hs,_,_,_,_,_,hU⟩ := hq
  have hn : ¬ IsCoprime f s := by
    intro hn
    have hh' : Aᵀ.toLin'.charpoly = f*g := by rw [Matrix.charpoly_toLin',Matrix.charpoly_transpose]; exact hh
    have he := (primary_kernel_finrank hc hh').trans hd
    have h := disjoint_ker_aeval_of_isCoprime Aᵀ.toLin' hn
    rw [← hker,disjoint_self] at h
    rw [h,finrank_bot] at he
    omega
  have hle (v w : ℚ[X]) (h : v ∣ w) : ker (aeval A.toLin' v) ≤ ker (aeval A.toLin' w) := by
    obtain ⟨u,rfl⟩ := h
    exact le_sup_left.trans sup_ker_aeval_le_ker_aeval_mul
  refine Prod.ext rfl ?_
  change W = U
  exact hW.trans ((le_antisymm (hle f s (hf.dvd_iff_not_isCoprime.mpr hn))
    (hle s f (hs.dvd_iff_not_isCoprime.mpr fun h => hn h.symm))).trans hU.symm)

end
end Matrices

namespace Matrices
open Matrix Polynomial Module LinearMap Real Finset
noncomputable section
variable {l : ℕ} {b : Body} {T : ℝ}

theorem quadraticPrimary_product (hl : 2 ≤ l) {p : QuadraticPair l} (ht : 0 ≤ T)
    (hp : p ∈ quadraticIncidences hl b T) {f g : ℚ[X]} (h : quadraticPrimary p f g) :
    rationalHeight p.2 * rationalHeight (transposePair p f).2 ≤
      kernelProductConstant (2+l) 2 l * T^(2*l) := by
  choose z hz hb using ((mem_quadraticIncidences hl).mp hp).1.1
  let A := Matrix.of z
  have he : A.map (Int.castRingHom ℚ) = p.1 := Matrix.ext fun i j => (hz i j).symm
  rw [quadraticPrimary_height h]
  obtain ⟨_,hg,_,_,hc,hd,hl',hh,hW⟩ := h
  have h' := complementary_height_bound ht (A := A) hb hg hc (hh.symm.trans (congrArg Matrix.charpoly he.symm))
  dsimp only at h'
  rw [he,hd,hl',← hW] at h'
  exact h'

/-- The transpose map swaps the heights on all incidences, including the
two planes over each matrix with two irreducible quadratic factors. -/
theorem quadratic_partner (hl : 2 ≤ l) (b : Body) (T : ℝ) :
    let I := quadraticIncidences hl b T
    ∃ (τ : I ≃ I) (f g : I → ℚ[X]),
      (∀ p, quadraticPrimary p.val (f p) (g p)) ∧
      ∀ p, (τ p).val = transposePair p.val (f p) := by
  classical
  intro I
  choose f g h using fun p : I => quadraticPrimary_exists hl p.property
  let τ : I → I := fun p => ⟨transposePair p.val (f p),quadraticPrimary_transpose hl p.property (h p)⟩
  have hi : Function.Injective τ := fun p q he => Subtype.ext
    (quadraticPrimary_injective (h p) (h q) (congrArg Subtype.val he))
  exact ⟨Equiv.ofBijective τ (⟨hi,Finite.surjective_of_injective hi⟩), f,g,h,fun _ => rfl⟩

private theorem overlap_card {I : Type*} [Fintype I] (τ : I ≃ I) (P : I → Prop)
    [DecidablePred P] :
    2 * (univ.filter P).card =
      (univ.filter fun i => P i ∨ P (τ i)).card + (univ.filter fun i => P i ∧ P (τ i)).card := by
  classical
  let S := univ.filter P
  let U := univ.filter fun i => P (τ i)
  have he : U.card = S.card := by
    refine card_bij (fun i _ => τ i) (fun i hi => by simpa [U,S] using hi)
      (fun i _ j _ he => τ.injective he) ?_
    intro i hi
    exact ⟨τ.symm i,by simpa [S,U] using hi,τ.apply_symm_apply _⟩
  have h1 : univ.filter (fun i => P i ∨ P (τ i)) = S ∪ U := by ext; simp [S,U]
  have h2 : univ.filter (fun i => P i ∧ P (τ i)) = S ∩ U := by ext; simp [S,U]
  rw [h1,h2,card_union_add_card_inter,he,two_mul]

theorem quadratic_upper_cutoff (hl : 2 ≤ l) (b : Body) (ht : 0 ≤ T) :
    patternCount (2+l) ![2,l] b T true * quadraticMultiplicity l ≤
      2 * quadraticIncidenceCount l b T (kernelProductConstant (2+l) 2 l * T^l) := by
  classical
  let I := quadraticIncidences hl b T
  let K := kernelProductConstant (2+l) 2 l
  let P := fun i : I => rationalHeight i.val.2 ≤ K*T^l
  obtain ⟨τ,f,g,h,hτ⟩ := quadratic_partner hl b T
  have hK : 1 ≤ K := one_le_kernelProductConstant _ _ _
  have hx (i : I) : P i ∨ P (τ i) := by
    have hh := quadraticPrimary_product hl ht i.property (h i)
    rw [← hτ i, Nat.mul_comm 2 l,pow_mul] at hh
    by_contra! h'
    have h1 : K*T^l < rationalHeight i.val.2 := lt_of_not_ge h'.1
    have h2 : K*T^l < rationalHeight (τ i).val.2 := lt_of_not_ge h'.2
    have hh' := (mul_le_mul_of_nonneg_left h2.le (show 0 ≤ K*T^l by positivity)).trans_lt (mul_lt_mul_of_pos_right h1 (rationalHeight_pos _))
    apply (hh'.trans_le hh).not_ge
    rw [← sq,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hh : univ.filter (fun i => P i ∨ P (τ i)) = univ := filter_true_of_mem (fun i _ => hx i)
  have he : (univ.filter P).card = quadraticIncidenceCount l b T (K*T^l) := by
    rw [quadraticIncidenceCount_eq hl]
    refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_
    · intro i hi
      exact mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
    · intro p hp
      exact ⟨⟨p,(mem_filter.mp hp).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩,rfl⟩
  rw [← quadraticIncidences_card hl,← he,overlap_card τ P,hh,card_univ,Fintype.card_coe]
  exact Nat.le_add_right _ _

end
end Matrices

namespace Matrices
open Matrix Polynomial Module LinearMap Real Finset
noncomputable section

theorem quadratic_lower_cutoff {j : ℕ} (hl : 2 ≤ j+1) (b : Body)
    {T δ : ℝ} (ht : 0 < T) (hfin : (lowHeightFamily 1 j b (2*δ) T).Finite) :
    2 * quadraticIncidenceCount (j+1) b T (T^(((j+1:ℕ):ℝ)-δ)) ≤
      patternCount (2+(j+1)) ![2,j+1] b T true * quadraticMultiplicity (j+1) +
        (lowHeightFamily 1 j b (2*δ) T).ncard := by
  classical
  let I := quadraticIncidences hl b T
  let D := T^(((j+1:ℕ):ℝ)-δ)
  let P := fun i : I => rationalHeight i.val.2 ≤ D
  obtain ⟨τ,f,g,h,hτ⟩ := quadratic_partner hl b T
  have he : (univ.filter P).card = quadraticIncidenceCount (j+1) b T D := by
    rw [quadraticIncidenceCount_eq hl]
    refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_
    · intro i hi
      exact mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
    · intro p hp
      exact ⟨⟨p,(mem_filter.mp hp).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩,rfl⟩
  rw [← quadraticIncidences_card hl,← he,overlap_card τ P]
  apply Nat.add_le_add
  · exact (card_filter_le _ _).trans (by rw [card_univ,Fintype.card_coe])
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro p hp
    obtain ⟨h1,h2⟩ := (mem_filter.mp hp).2
    rw [Set.Finite.coe_toFinset]
    have hm : rationalHeight p.val.2 * rationalHeight (τ p).val.2 ≤ D*D :=
      mul_le_mul h1 h2 (rationalHeight_pos _).le (by unfold D; positivity)
    rw [hτ p,quadraticPrimary_height (h p)] at hm
    obtain ⟨hf,hg,_,_,hc,hd,hl',hh,hW⟩ := h p
    refine ⟨((mem_quadraticIncidences hl).mp p.property).1,
      f p,g p,hf,hg,hc,hd,hl',hh,hW,hm.trans_eq ?_⟩
    unfold D lowOrderCutoff
    rw [← Real.rpow_add ht]
    congr 1
    push_cast
    ring

end
end Matrices

namespace Matrices
open Real Filter
open scoped Topology

noncomputable def quadraticScale (l : ℕ) (T : ℝ) :=
  T^((2+l)^2-2*l)*log T

def QuadraticIncidenceLimit (l : ℕ) (b : Body) (K : ℝ) : Prop :=
  ∀ {x C : ℝ}, 0 < x → x ≤ l → 0 < C →
    Tendsto (fun T => (quadraticIncidenceCount l b T (C*T^x) : ℝ) / quadraticScale l T)
      atTop (𝓝 (K*x))

theorem quadratic_limit_of_incidence {l : ℕ} (hl : 2 ≤ l) (b : Body) {K : ℝ}
    (h : QuadraticIncidenceLimit l b K) :
    Tendsto (fun T => (patternCount (2+l) ![2,l] b T true : ℝ) / quadraticScale l T)
      atTop (𝓝 ((2:ℝ) * (K*l) / quadraticMultiplicity l)) := by
  obtain _|j := l
  · omega
  let l := j+1
  let r : ℝ := quadraticMultiplicity l
  have hr : 0 < r := by unfold r quadraticMultiplicity; split <;> norm_num
  have hl' : 0 < (l:ℝ) := by unfold l; positivity
  let Q := fun T => (patternCount (2+l) ![2,l] b T true : ℝ) / quadraticScale l T
  have hscale {T : ℝ} (ht : 1 < T) : 0 < quadraticScale l T := by
    unfold quadraticScale
    exact mul_pos (pow_pos (by linarith) _) (log_pos ht)
  suffices hh : Tendsto (fun T => Q T*r) atTop (𝓝 (2*(K*l))) by
    simpa only [mul_div_cancel_right₀ _ hr.ne'] using hh.div_const r
  apply tendsto_order.mpr
  constructor
  · intro v hv
    have hc : ContinuousAt (fun d : ℝ => 2*(K*((l:ℝ)-d))) 0 := by fun_prop
    have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, v < 2*(K*((l:ℝ)-δ)) :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by simpa using hv))
    obtain ⟨δ,hδ,hp,hx⟩ := (hδ.and ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      (eventually_lt_nhds hl' |>.filter_mono nhdsWithin_le_nhds))).exists
    have hpos : 0 < δ := hp
    have hi := h (x := (l:ℝ)-δ) (sub_pos.mpr hx) (sub_le_self _ hpos.le) zero_lt_one
    have ho := (lowHeight_isLittleO 1 j b (show 0 < 2*δ by positivity)).tendsto_div_nhds_zero
    have hb := ((hi.const_mul 2).sub ho).eventually (lt_mem_nhds (by simpa using hδ))
    filter_upwards [hb,eventually_gt_atTop (1:ℝ),
      lowHeight_decay 1 j b (show 0 < 2*δ by positivity) zero_lt_one] with T ht hT hh
    simp only [one_mul] at ht
    refine lt_of_lt_of_le ht ?_
    have he := quadratic_lower_cutoff hl b (show 0 < T by linarith) hh.1
    have hh' := (Nat.cast_le (α := ℝ)).mpr he
    rw [Nat.cast_add (_ * _) _,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hh'
    unfold Q
    rw [← mul_div_assoc,show T ^ ((1+1+(j+1))^2-(1+1)*(j+1))*log T = quadraticScale (j+1) T from rfl,← sub_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hh') (hscale hT).le
  · intro v hv
    let C := kernelProductConstant (2+l) 2 l
    have hc : 0 < C := zero_lt_one.trans_le (one_le_kernelProductConstant ..)
    have hi := h (x := (l:ℝ)) hl' le_rfl hc
    filter_upwards [(hi.const_mul 2).eventually (gt_mem_nhds hv),eventually_gt_atTop (1:ℝ)]
      with T ht hT
    rw [Real.rpow_natCast] at ht
    refine lt_of_le_of_lt ?_ ht
    unfold Q
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (hscale hT).le
    unfold r C l
    exact_mod_cast quadratic_upper_cutoff hl b (show 0 ≤ T by linarith)

end Matrices
