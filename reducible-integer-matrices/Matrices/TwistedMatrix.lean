module

public import Matrices.TwistedFrame
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section


open Matrix Polynomial Module
namespace Matrices

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
  [CharP K p] {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι}

omit [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p] in
def frameMatrix (r : TwistedFrame p σ K) : Matrix ι ι K :=
  Matrix.of fun i => (r.val i).val

omit [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p] in
theorem frameMatrix_unit [DecidableEq ι] (r : TwistedFrame p σ K) :
    IsUnit (frameMatrix r) :=
  Matrix.linearIndependent_rows_iff_isUnit.mp r.property

theorem twisted_expansion (r : TwistedFrame p σ K) (x : ι → K) (hx : Twisted p σ x) :
    ∃ c : ι → ZMod p, (fun i => algebraMap (ZMod p) K (c i)) ᵥ* frameMatrix r = x := by
  let b := basisOfLinearIndependentOfCardEqFinrank' _ r.property (by simp)
  have he : ⇑b = fun i => (r.val i).val := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hb (i : ι) : Twisted p σ (b i) := by rw [he]; exact (r.val i).property
  have ht := (twisted_coords b hb (b.equivFun x)).mp (by simpa using hx)
  choose c hc using fun i => mem_zmod_of_pow_eq (p := p) _ (ht i)
  refine ⟨c, ?_⟩
  have hu := b.equivFun.symm_apply_apply x
  rw [b.equivFun_symm_apply, he] at hu
  rw [funext hc]
  ext i
  simpa only [vecMul_apply_eq_sum, frameMatrix, of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using congrFun hu i

/-- Descend diagonal multiplication to the prime field. The marked row
representing the constant function 1 will control the multiplicity. -/
theorem twisted_matrix_exists [DecidableEq ι] (r : TwistedFrame p σ K) (v : TwistedVec p σ K) :
    ∃ (A : Matrix ι ι (ZMod p)) (c : ι → ZMod p),
      A.map (algebraMap (ZMod p) K) * frameMatrix r = frameMatrix r * diagonal v.val ∧
      (fun i => algebraMap (ZMod p) K (c i)) ᵥ* frameMatrix r = 1 ∧
      ∀ i, aeval (v.val i) A.charpoly = 0 := by
  obtain ⟨c,hc⟩ := twisted_expansion r 1 (fun _ => by simp)
  have ht (i : ι) : Twisted p σ ((r.val i).val * v.val) := by
    intro j
    rw [Pi.mul_apply, Pi.mul_apply, (r.val i).property j, v.property j, mul_pow]
  choose w hw using fun i => twisted_expansion r _ (ht i)
  let A := Matrix.of w
  have hA : A.map (algebraMap (ZMod p) K) * frameMatrix r = frameMatrix r * diagonal v.val := by
    ext i j
    rw [mul_diagonal]
    exact congrFun (hw i) j
  refine ⟨A,c,hA,hc,fun i => ?_⟩
  let u := (frameMatrix_unit r).unit
  have he : A.map (algebraMap (ZMod p) K) = u.val * diagonal v.val * (u⁻¹).val := by
    rw [← show A.map (algebraMap (ZMod p) K) * u.val = u.val * diagonal v.val from hA,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [aeval_def, ← eval_map, ← charpoly_map, he, charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, charpoly_diagonal,
    eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem unique_marked_frame {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A S T : Matrix ι ι K) (c v : ι → K) (hv : Function.Injective v) (hS : IsUnit S)
    (hs : A * S = S * diagonal v) (ht : A * T = T * diagonal v)
    (cs : c ᵥ* S = 1) (ct : c ᵥ* T = 1) : S = T := by
  let U := S⁻¹ * T
  have he : S * U = T := by
    rw [show U = S⁻¹ * T from rfl, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp hS), Matrix.one_mul]
  have hcomm : diagonal v * U = U * diagonal v := by
    apply hS.mul_right_inj.mp
    rw [← Matrix.mul_assoc, ← hs, Matrix.mul_assoc, he, ← Matrix.mul_assoc, he, ht]
  have hoff (i j : ι) (h : i ≠ j) : U i j = 0 := by
    have hh := congrArg (fun M => M i j) hcomm
    simp only [diagonal_mul, mul_diagonal] at hh
    by_contra hn
    rw [mul_comm (U i j)] at hh
    exact h (hv (mul_right_cancel₀ hn hh))
  have hone : (1 : ι → K) ᵥ* U = 1 := by rw [← cs, vecMul_vecMul, he, ct, cs]
  have hU : U = 1 := by
    ext i j
    rw [Matrix.one_apply]
    by_cases h : i = j
    · subst j
      have hh := congrFun hone i
      rw [vecMul_apply_eq_sum, Finset.sum_eq_single i] at hh
      · simpa using hh
      · intro j _ hj
        rw [hoff j i hj, mul_zero]
      · simp
    · simp [h, hoff i j h]
  rwa [hU, Matrix.mul_one] at he


abbrev TwistedLabels {ι : Type*} (p : ℕ) (σ : Equiv.Perm ι) (K : Type*) [Field K] :=
  {v : TwistedVec p σ K // Function.Injective v.val}

theorem frame_encoding [DecidableEq ι] [Finite K] (σ : Equiv.Perm ι) :
    ∃ e : (TwistedLabels p σ K × TwistedFrame p σ K) ↪
      Matrix ι ι (ZMod p) × (ι → ZMod p) × (ι → ι),
      ∀ x i, aeval (x.1.val.val i) (e x).1.charpoly = 0 := by
  classical
  let X := TwistedLabels p σ K × TwistedFrame p σ K
  choose A c h using fun x : X => twisted_matrix_exists x.2 x.1.val
  have he (M : Matrix ι ι (ZMod p)) : Nonempty (M.charpoly.rootSet K ↪ ι) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Set.fintypeCard_eq_ncard]
    exact (M.charpoly.ncard_rootSet_le K).trans_eq M.charpoly_natDegree_eq_dim
  let d (M : Matrix ι ι (ZMod p)) := (he M).some
  let l (x : X) (i : ι) : (A x).charpoly.rootSet K :=
    ⟨x.1.val.val i, (mem_rootSet_of_ne (A x).charpoly_monic.ne_zero).mpr ((h x).2.2 i)⟩
  let u (x : X) := (A x, c x, fun i => d (A x) (l x i))
  refine ⟨⟨u,?_⟩, fun x i => (h x).2.2 i⟩
  intro x y heq
  obtain ⟨hA,hc,hl⟩ := Prod.mk.inj heq |>.imp_right Prod.mk.inj
  have hv : x.1.val.val = y.1.val.val := by
    ext i
    have hu := congrFun hl i
    exact (show ∀ (M N : Matrix ι ι (ZMod p)) (a : M.charpoly.rootSet K)
        (b : N.charpoly.rootSet K), M = N → d M a = d N b → a.val = b.val by
      rintro M _ a b rfl hab
      exact congrArg Subtype.val ((d M).injective hab)) _ _ _ _ hA hu
  refine Prod.ext (Subtype.ext (Subtype.ext hv)) ?_
  have hxy := unique_marked_frame ((A x).map (algebraMap (ZMod p) K))
    (frameMatrix x.2) (frameMatrix y.2) (fun i => algebraMap (ZMod p) K (c x i))
    x.1.val.val x.1.property (frameMatrix_unit x.2) (h x).1
    (by rw [hA, hv]; exact (h y).1) (h x).2.1 (by rw [hc]; exact (h y).2.1)
  exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun M => M i) hxy))

end Matrices
