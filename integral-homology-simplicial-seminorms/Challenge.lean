module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Group.SeparationQuotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Computability.Primrec.List
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
@[expose] public section
namespace ZeroSeminorm
noncomputable section
universe u v w y z l
variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]
  {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {C' : Type w} [NormedAddCommGroup C'] [NormedSpace ℝ C']
  {T' : Type y} [NormedAddCommGroup T'] [NormedSpace ℝ T']
def Exact (b : T →L[ℝ] C) : Submodule ℝ (T →L[ℝ] ℝ) where
  carrier := {u | ∃ f : C →ₗ[ℝ] ℝ, ∀ t, f (b t) = u t}
  zero_mem' := ⟨0,fun _ => rfl⟩
  add_mem' := by
    rintro u v ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g,fun t => congrArg₂ (· + ·) (hf t) (hg t)⟩
  smul_mem' := by
    rintro r u ⟨f,hf⟩
    exact ⟨r • f,fun t => congrArg (r • ·) (hf t)⟩
def Boundaries (b : T →L[ℝ] C) : @Submodule ℝ (Exact b) Real.semiring
    (inferInstance : SeminormedAddCommGroup (Exact b)).toAddCommGroup.toAddCommMonoid
    (inferInstance : NormedSpace ℝ (Exact b)).toModule where
  carrier := {u | ∃ f : C →L[ℝ] ℝ, ∀ t, f (b t) = u.val t}
  zero_mem' := ⟨0,fun _ => rfl⟩
  add_mem' := by
    rintro u v ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g,fun t => congrArg₂ (· + ·) (hf t) (hg t)⟩
  smul_mem' := by
    rintro r u ⟨f,hf⟩
    exact ⟨r • f,fun t => congrArg (r • ·) (hf t)⟩
abbrev EH (b : T →L[ℝ] C) := ↥(Exact b) ⧸ Boundaries b
def nullSpace (G : Type z) [SeminormedAddCommGroup G] [NormedSpace ℝ G] : Submodule ℝ G :=
  (SeparationQuotient.mkCLM ℝ G).toLinearMap.ker
def restrictExact (b : T →L[ℝ] C) (b' : T' →L[ℝ] C')
    (i : C →L[ℝ] C') (j : T →L[ℝ] T') (h : ∀ t, i (b t) = b' (j t)) :
    Exact b' →ₗ[ℝ] Exact b where
  toFun := fun u => ⟨u.val.comp j, by
    obtain ⟨f,hf⟩ := u.property
    exact ⟨f.comp i.toLinearMap,fun t => by rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      h, hf, ContinuousLinearMap.comp_apply]⟩⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
def restrictEH (b : T →L[ℝ] C) (b' : T' →L[ℝ] C')
    (i : C →L[ℝ] C') (j : T →L[ℝ] T') (h : ∀ t, i (b t) = b' (j t)) :
    EH b' →ₗ[ℝ] EH b :=
  (Boundaries b').liftQ ((Boundaries b).mkQ.comp (restrictExact b b' i j h)) (by
    intro u hu
    obtain ⟨f,hf⟩ := hu
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨f.comp i,fun t => by rw [ContinuousLinearMap.comp_apply,h,hf]; rfl⟩)
def incZ (b : T →L[ℝ] C) (Z : Submodule ℝ (T →L[ℝ] ℝ)) (h : Exact b ≤ Z) :
    Exact b →L[ℝ] Z :=
  (Exact b).subtypeL.codRestrict Z (fun u => h u.property)
def fullB (b : T →L[ℝ] C) (Z : Submodule ℝ (T →L[ℝ] ℝ)) (h : Exact b ≤ Z) : @Submodule ℝ Z Real.semiring
    (inferInstance : SeminormedAddCommGroup Z).toAddCommGroup.toAddCommMonoid
    (inferInstance : NormedSpace ℝ Z).toModule :=
  (Boundaries b).map (incZ b Z h).toLinearMap
abbrev Full (b : T →L[ℝ] C) (Z : Submodule ℝ (T →L[ℝ] ℝ)) (h : Exact b ≤ Z) :=
  ↥Z ⧸ fullB b Z h
end
end ZeroSeminorm
namespace ZeroSeminorm
noncomputable section
abbrev Exponent := ↥(Set.Ioo (0 : ℝ) 1)
def Large (G : Type*) [SeminormedAddCommGroup G] [NormedSpace ℝ G] : Prop :=
  ∃ x : Exponent → G, LinearIndependent ℝ x ∧ ∀ r, ‖x r‖ = 0
end
end ZeroSeminorm
namespace ZeroSeminorm
noncomputable section
open Filter Topology
open scoped ContDiff
universe u v
variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C]
  {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T]
structure CoverData (b : T →L[ℝ] C) where
  I : (ℝ → ℝ) →ₗ[ℝ] C →ₗ[ℝ] ℝ
  weight : (ℝ → ℝ) →ₗ[ℝ] ℝ
  z : ℕ → C
  P : ℕ → T
  boundary : ∀ j, b (P j) = z (j+1) - z 0
  K : ℝ
  nonneg : 0 ≤ K
  level : ∀ j, ‖z j‖ ≤ K
  total : weight (fun _ => 1) = 1
  support : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ D : ℝ, 0 ≤ D →
    (∀ t, |t| ≤ K → |f t| ≤ D) → |weight f| ≤ K * D
  shift : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ j, I f (z j) = weight (fun t => f (j+t))
  bounded : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ D : ℝ, 0 ≤ D →
    (∀ t, |f t| ≤ D) → ∀ c, ‖I f c‖ ≤ K * D * ‖c‖
  stokes : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ D : ℝ, 0 ≤ D →
    (∀ t, ‖deriv f t‖ ≤ D) → ∀ w, ‖I f (b w)‖ ≤ K * D * ‖w‖
end
end ZeroSeminorm
namespace ZeroSeminorm
noncomputable section
@[implicit_reducible] def Chain (α : Type*) := α →₀ ℝ
namespace Chain
variable {α β : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
instance : AddCommGroup (Chain α) := inferInstanceAs (AddCommGroup (α →₀ ℝ))
instance : Module ℝ (Chain α) := inferInstanceAs (Module ℝ (α →₀ ℝ))
instance : Norm (Chain α) := ⟨fun x => Finsupp.sum x (fun _ a => ‖a‖)⟩
theorem norm_sum (x : Chain α) :
    ‖x‖ = ∑ a ∈ Finsupp.support x, ‖Finsupp.toFun x a‖ := rfl
theorem norm_core (α : Type*) : NormedSpace.Core ℝ (Chain α) where
  norm_nonneg := by intro x; rw [norm_sum]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  norm_triangle := by
    classical
    intro x y
    let s := Finsupp.support x ∪ Finsupp.support y
    have hu (z : Chain α) (hz : Finsupp.support z ⊆ s) :
        ‖z‖ = ∑ a ∈ s, ‖Finsupp.toFun z a‖ :=
      Finsupp.sum_of_support_subset z hz (fun _ a => ‖a‖) (by simp)
    rw [hu (x+y) (Finsupp.support_add (g₁ := (x : α →₀ ℝ)) (g₂ := (y : α →₀ ℝ))),
      hu x Finset.subset_union_left,hu y Finset.subset_union_right,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun a _ => ?_)
    exact norm_add_le (Finsupp.toFun x a) (Finsupp.toFun y a)
  norm_smul := by
    intro c x
    change Finsupp.sum (c • (x : α →₀ ℝ)) (fun _ a => ‖a‖) = _
    rw [Finsupp.sum_smul_index (by simp),norm_sum,Finset.mul_sum]
    simp [Finsupp.sum,norm_mul]
    rfl
  norm_eq_zero_iff := by
    intro x
    rw [norm_sum]
    constructor
    · intro h
      apply Finsupp.ext; intro a
      by_contra hn
      have hh := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => norm_nonneg (Finsupp.toFun x i))).mp h a (Finsupp.mem_support_iff.mpr hn)
      exact hn (norm_eq_zero.mp hh)
    · intro h
      simp [h]
instance : NormedAddCommGroup (Chain α) := NormedAddCommGroup.ofCore (norm_core α)
instance : NormedSpace ℝ (Chain α) := ⟨fun c x => ((norm_core α).norm_smul c x).le⟩
def basis (a : α) : Chain α := Finsupp.single a 1
@[simp] theorem norm_basis (a : α) : ‖basis a‖ = 1 := by
  change Finsupp.sum (Finsupp.single a (1:ℝ)) (fun _ x => ‖x‖) = 1
  rw [Finsupp.sum_single_index (by simp),norm_one]
theorem ext {f g : Chain α →L[ℝ] E} (h : ∀ a, f (basis a) = g (basis a)) :
    f = g := by
  apply ContinuousLinearMap.coe_injective
  apply Finsupp.lhom_ext
  intro a c
  have he : Finsupp.single a c = (c • basis a : Chain α) := by
    change Finsupp.single a c = c • Finsupp.single a (1:ℝ)
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [he]
  change f (c • basis a) = g (c • basis a)
  rw [map_smul,map_smul,h]
theorem bound {f : Chain α →ₗ[ℝ] E} {K : ℝ} (h : ∀ a, ‖f (basis a)‖ ≤ K)
    (x : Chain α) : ‖f x‖ ≤ K * ‖x‖ := by
  have he : x = ∑ a ∈ Finsupp.support x, Finsupp.toFun x a • basis a := by
    change (x : α →₀ ℝ) = ∑ a ∈ Finsupp.support x, Finsupp.toFun x a • Finsupp.single a (1:ℝ)
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single x).symm
  rw [norm_sum,Finset.mul_sum]; conv_lhs => rw [he]
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [map_smul,norm_smul,mul_comm K]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
def extend (f : α → E) (K : ℝ) (h : ∀ a, ‖f a‖ ≤ K) : Chain α →L[ℝ] E :=
  let L : Chain α →ₗ[ℝ] E := Finsupp.linearCombination ℝ f
  L.mkContinuous K (bound (fun a => by
    change ‖Finsupp.linearCombination ℝ f (Finsupp.single a 1)‖ ≤ K
    rw [Finsupp.linearCombination_single,one_smul]
    exact h a))
@[simp] theorem extend_basis (f : α → E) (K : ℝ) (h : ∀ a, ‖f a‖ ≤ K) (a : α) :
    extend f K h (basis a) = f a := by
  change Finsupp.linearCombination ℝ f (Finsupp.single a 1) = _
  rw [Finsupp.linearCombination_single,one_smul]
end Chain
end
end ZeroSeminorm
namespace ZeroSeminorm.Bar
variable {n : ℕ}
def interchange (p : Fin (n+2) × Fin (n+1)) : Fin (n+2) × Fin (n+1) :=
  if _h : p.1.val ≤ p.2.val then (p.2.succ,⟨p.1.val, by omega⟩)
  else (p.2.castSucc,⟨p.1.val-1,by omega⟩)
theorem interchange_involutive (p : Fin (n+2) × Fin (n+1)) :
    interchange (interchange p) = p := by
  rcases p with ⟨i,j⟩
  simp only [interchange]
  split <;> dsimp only [Fin.val_succ,Fin.val_castSucc] <;> split <;>
    apply Prod.ext <;> apply Fin.ext <;>
    simp only [Fin.val_castSucc,Fin.val_succ] at * <;> omega
theorem interchange_ne (p : Fin (n+2) × Fin (n+1)) : interchange p ≠ p := by
  intro h
  have he := congrArg Prod.fst h
  unfold interchange at he
  split at he <;> simp only [Fin.ext_iff, Fin.val_castSucc,Fin.val_succ] at he <;> omega
theorem interchange_face (p : Fin (n+2) × Fin (n+1)) :
    (interchange p).1.succAbove ∘ (interchange p).2.succAbove =
      p.1.succAbove ∘ p.2.succAbove := by
  funext k
  apply Fin.ext
  unfold interchange
  split <;> simp only [Function.comp_apply, Fin.succAbove] <;>
    split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega
theorem interchange_sign (p : Fin (n+2) × Fin (n+1)) :
    (-1:ℝ)^(interchange p).1.val * (-1:ℝ)^(interchange p).2.val =
      -((-1:ℝ)^p.1.val * (-1:ℝ)^p.2.val) := by
  simp only [← pow_add,interchange]
  split
  · simp only [Fin.val_succ]
    rw [show p.2.val+1+p.1.val = (p.1.val+p.2.val)+1 by omega,pow_succ,mul_neg_one]
  · simp only [Fin.val_castSucc]
    rw [show p.1.val+p.2.val = p.2.val+(p.1.val-1)+1 by omega,pow_succ,mul_neg_one,neg_neg]
theorem cancel_faces {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : (Fin n → Fin (n+2)) → E) :
    ∑ i : Fin (n+2), ∑ j : Fin (n+1),
      (-1:ℝ)^i.val • (-1:ℝ)^j.val • x (i.succAbove ∘ j.succAbove) = 0 := by
  let f := fun p : Fin (n+2) × Fin (n+1) =>
    (-1:ℝ)^p.1.val • (-1:ℝ)^p.2.val • x (p.1.succAbove ∘ p.2.succAbove)
  rw [← Fintype.sum_prod_type f]
  refine Finset.sum_involution (fun p _ => interchange p) ?_
    (fun p _ _ => interchange_ne p) (fun _ _ => Finset.mem_univ _)
    (fun p _ => interchange_involutive p)
  intro p _
  simp only [f,smul_smul,interchange_face,interchange_sign,neg_smul,add_neg_cancel]
end ZeroSeminorm.Bar
namespace ZeroSeminorm.Bar
noncomputable section
open Cardinal
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H] {n : ℕ}
abbrev C (G : Type*) (n : ℕ) := Chain (Fin n → G)
abbrev Co (G : Type*) (n : ℕ) := C G n →L[ℝ] ℝ
def normTuple (x : Fin (n+1) → G) : Fin n → G := fun i => (x 0)⁻¹ * x i.succ
def unitTuple (x : Fin n → G) : Fin (n+1) → G := Fin.cons 1 x
def gen (x : Fin (n+1) → G) : C G n := Chain.basis (normTuple x)
@[simp] theorem gen_unit (x : Fin n → G) : gen (unitTuple x) = Chain.basis x := by
  have he : normTuple (unitTuple x) = x := by
    funext j
    simp [normTuple,unitTuple]
  rw [gen,he]
@[simp] theorem norm_gen (x : Fin (n+1) → G) : ‖gen x‖ = 1 := Chain.norm_basis _
theorem gen_inv (a : G) (x : Fin (n+1) → G) :
    gen (fun i => a * x i) = gen x := by
  unfold gen
  congr 1
  funext i
  simp [normTuple,mul_assoc]
theorem gen_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : C G n →L[ℝ] E} (h : ∀ x : Fin (n+1) → G, f (gen x) = g (gen x)) :
    f = g := Chain.ext (fun a => by simpa only [gen_unit] using h (unitTuple a))
theorem gen_bound (f : Co G n) (x : Fin (n+1) → G) : ‖f (gen x)‖ ≤ ‖f‖ := by
  simpa only [norm_gen,mul_one] using f.le_opNorm (gen x)
def fromTuple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin (n+1) → G) → E) (M : ℝ) (hf : ∀ x, ‖f x‖ ≤ M) :
    C G n →L[ℝ] E := Chain.extend (fun x => f (unitTuple x)) M (fun _ => hf _)
theorem fromTuple_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin (n+1) → G) → E} {M : ℝ} {hf : ∀ x, ‖f x‖ ≤ M}
    (hi : ∀ a : G, ∀ x : Fin (n+1) → G, f (fun i => a * x i) = f x)
    (x : Fin (n+1) → G) : fromTuple f M hf (gen x) = f x := by
  rw [fromTuple,gen,Chain.extend_basis]
  have he : unitTuple (normTuple x) = fun i => (x 0)⁻¹ * x i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unitTuple]
    · simp [unitTuple,normTuple]
  rw [he,hi]
def faces (x : Fin (n+2) → G) : C G n :=
  ∑ i : Fin (n+2), (-1:ℝ)^i.val • gen (x ∘ i.succAbove)
def bd (G : Type*) [Group G] (n : ℕ) : C G (n+1) →L[ℝ] C G n :=
  fromTuple faces (n+2) (fun x => by
    exact (norm_sum_le _ _).trans (by simp [norm_smul,norm_pow]))
theorem bd_gen (x : Fin (n+2) → G) : bd G n (gen x) =
    ∑ i : Fin (n+2), (-1:ℝ)^i.val • gen (x ∘ i.succAbove) := by
  refine fromTuple_gen (f := faces) ?_ x
  intro a y
  unfold faces
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg ((-1:ℝ)^i.val • ·) (gen_inv a (y ∘ i.succAbove))
theorem bd_bd (x : C G (n+2)) : bd G n (bd G (n+1) x) = 0 := by
  have h : (bd G n).comp (bd G (n+1)) = 0 := by
    apply gen_ext
    intro y
    rw [ContinuousLinearMap.comp_apply,bd_gen,map_sum]
    simp only [map_smul,bd_gen,Finset.smul_sum,zero_apply]
    exact cancel_faces (n := n+1) (fun a => gen (y ∘ a))
  exact DFunLike.congr_fun h x
def Z (G : Type*) [Group G] (n : ℕ) : Submodule ℝ (Co G n) where
  carrier := {u | ∀ w, u (bd G n w) = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro a b ha hb w
    change a (bd G n w) + b (bd G n w) = 0
    rw [ha w,hb w,add_zero]
  smul_mem' := by
    intro r a ha w
    change r • a (bd G n w) = 0
    rw [ha w,smul_zero]
theorem exact_le (G : Type*) [Group G] (n : ℕ) : Exact (bd G n) ≤ Z G (n+1) := by
  rintro u ⟨f,hf⟩ w
  rw [← hf,bd_bd,map_zero]
abbrev HBound (G : Type*) [Group G] (n : ℕ) := Full (bd G n) (Z G (n+1)) (exact_le G n)
end
end ZeroSeminorm.Bar
namespace ZeroSeminorm.Bar
noncomputable section
universe u v w
variable {G : Type u} [Group G] {H : Type v} [Group H] {K : Type w} [Group K] {n : ℕ}
abbrev B (G : Type*) [Group G] (n : ℕ) := fullB (bd G n) (Z G (n+1)) (exact_le G n)
theorem memB (x : Z G (n+1)) : x ∈ B G n ↔ ∃ f : Co G n, f.comp (bd G n) = x.val := by
  constructor
  · rintro ⟨y,⟨f,hf⟩,rfl⟩
    exact ⟨f,ContinuousLinearMap.ext hf⟩
  · rintro ⟨f,hf⟩
    have hh : ∀ t, f (bd G n t) = x.val t := DFunLike.congr_fun hf
    exact ⟨⟨x.val,⟨f.toLinearMap,hh⟩⟩,⟨f,hh⟩,rfl⟩
theorem norm_of_gens (f : Co G n) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x : Fin (n+1) → G, ‖f (gen x)‖ ≤ K) : ‖f‖ ≤ K :=
  f.opNorm_le_bound hK (Chain.bound (f := f.toLinearMap)
    (fun a => by rw [ContinuousLinearMap.coe_coe,← gen_unit]; exact h _))
structure CochainMap (G : Type*) [Group G] (H : Type*) [Group H] where
  act : ∀ n : ℕ, Co G n →L[ℝ] Co H n
  norm : ∀ n f, ‖act n f‖ ≤ ‖f‖
  comm : ∀ n f, act (n+1) (f.comp (bd G n)) = (act n f).comp (bd H n)
namespace CochainMap
def coc (φ : CochainMap G H) (n : ℕ) : Z G n →L[ℝ] Z H n :=
  ((φ.act n).comp (Z G n).subtypeL).codRestrict (Z H n) (by
    intro x w
    have hz : x.val.comp (bd G n) = 0 := ContinuousLinearMap.ext x.property
    have he := φ.comm n x.val
    rw [hz,map_zero] at he
    exact DFunLike.congr_fun he.symm w)
def lift (φ : CochainMap G H) (n : ℕ) : HBound G n →L[ℝ] HBound H n :=
  (B G n).liftQL ((B H n).mkQL.comp (φ.coc (n+1))) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (memB _).mpr
    obtain ⟨f,hf⟩ := (memB _).mp hx
    refine ⟨φ.act n f,?_⟩
    change (φ.act n f).comp (bd H n) = φ.act (n+1) x.val
    rw [← hf,φ.comm])
end CochainMap
def pullCo (φ : H →* G) (n : ℕ) : Co G n →ₗ[ℝ] Co H n where
  toFun := fun f => fromTuple (fun x : Fin (n+1) → H => f (gen (φ ∘ x))) ‖f‖
    (fun x => gen_bound f _)
  map_add' := by
    intro f g
    apply Chain.ext
    intro x
    simp only [fromTuple,Chain.extend_basis,add_apply]
  map_smul' := by
    intro c f
    apply Chain.ext
    intro x
    simp only [fromTuple,Chain.extend_basis,smul_apply,RingHom.id_apply]
theorem pullCo_gen (φ : H →* G) (f : Co G n) (x : Fin (n+1) → H) :
    pullCo φ n f (gen x) = f (gen (φ ∘ x)) := by
  refine fromTuple_gen (f := fun y : Fin (n+1) → H => f (gen (φ ∘ y))) (M := ‖f‖) (hf := fun _ => gen_bound f _) ?_ x
  intro a y
  have he : φ ∘ (fun i => a * y i) = fun i => φ a * (φ ∘ y) i :=
    funext (fun i => map_mul _ _ _)
  rw [he,gen_inv]
theorem pullCo_norm (φ : H →* G) (f : Co G n) : ‖pullCo φ n f‖ ≤ ‖f‖ :=
  norm_of_gens _ (norm_nonneg _) (fun x => by rw [pullCo_gen]; exact gen_bound _ _)
def pull (φ : H →* G) : CochainMap G H where
  act := fun n => (pullCo φ n).mkContinuous 1 (fun f => by rw [one_mul]; exact pullCo_norm _ _)
  norm := fun _ f => pullCo_norm φ f
  comm := by
    intro n f
    change pullCo φ (n+1) (f.comp (bd G n)) = (pullCo φ n f).comp (bd H n)
    apply gen_ext
    intro x
    simp only [pullCo_gen,ContinuousLinearMap.comp_apply,bd_gen,map_sum,map_smul]
    rfl
end
end ZeroSeminorm.Bar
namespace ZeroSeminorm.Digits
open scoped commutatorElement
open SemidirectProduct Multiplicative
variable {L P : Type*} [Group L] [Group P]
def shift (L : Type*) [Group L] : Multiplicative ℤ →* MulAut (ℤ → L) where
  toFun := fun k => {
    toFun := fun f j => f (j-k.toAdd)
    invFun := fun f j => f (j+k.toAdd)
    left_inv := fun f => funext (fun j => by simp)
    right_inv := fun f => funext (fun j => by simp)
    map_mul' := fun _ _ => rfl
  }
  map_one' := by ext f j; change f (j-0) = f j; rw [sub_zero]
  map_mul' := by
    intro k l
    ext f j
    change f (j-(k.toAdd+l.toAdd)) = f (j-k.toAdd-l.toAdd)
    rw [sub_add_eq_sub_sub]
abbrev Wreath (L : Type*) [Group L] := (ℤ → L) ⋊[shift L] Multiplicative ℤ
def diagonal (L : Type*) [Group L] : L →* Wreath L :=
  inl.comp { toFun := fun x _ => x, map_one' := rfl, map_mul' := fun _ _ => rfl }
abbrev FTwo := FreeGroup Bool
def diag2 (P : Type*) [Group P] : P →* Wreath (Wreath P) :=
  (diagonal (Wreath P)).comp (diagonal P)
end ZeroSeminorm.Digits
namespace ZeroSeminorm.Bar
noncomputable section
open Digits
def Deflation (P : Type*) [Group P] (n : ℕ) : Prop := ∀ φ : FTwo →* Wreath (Wreath P),
    ∃ D : HBound FTwo n →L[ℝ] HBound φ.range n,
      (∀ x, ‖D x‖ ≤ ‖x‖) ∧ Function.LeftInverse D ((pull φ.rangeRestrict).lift n)
end
end ZeroSeminorm.Bar
namespace ZeroSeminorm.Raw
noncomputable section
open Chain
variable {X Y : Type*} {n : ℕ}
abbrev R (X : Type*) (n : ℕ) := Chain (Fin (n+1) → X)
def push (f : X → Y) (n : ℕ) : R X n →L[ℝ] R Y n :=
  extend (fun x => basis (f ∘ x)) 1 (fun _ => (norm_basis _).le)
@[simp] theorem push_basis (f : X → Y) (x : Fin (n+1) → X) :
    push f n (basis x) = basis (f ∘ x) := extend_basis _ _ _ _
def bd (X : Type*) (n : ℕ) : R X (n+1) →L[ℝ] R X n :=
  extend (fun x : Fin (n+2) → X => ∑ i : Fin (n+2), (-1:ℝ)^i.val • basis (x ∘ i.succAbove))
    (n+2) (fun _ => (norm_sum_le _ _).trans (by simp [norm_smul,norm_pow]))
theorem bd_basis (x : Fin (n+2) → X) : bd X n (basis x) =
    ∑ i : Fin (n+2), (-1:ℝ)^i.val • basis (x ∘ i.succAbove) := extend_basis _ _ _ _
theorem bd_push (f : X → Y) (x : R X (n+1)) :
    bd Y n (push f (n+1) x) = push f n (bd X n x) := by
  have he : (bd Y n).comp (push f (n+1)) = (push f n).comp (bd X n) := by
    apply Chain.ext
    intro a
    simp only [ContinuousLinearMap.comp_apply,push_basis,bd_basis,map_sum,map_smul]
    rfl
  exact DFunLike.congr_fun he x
structure VertexMap.{u} (X : Type u) where
  act : ∀ n : ℕ, R X n →L[ℝ] R X n
  comm : ∀ n x, bd X n (act (n+1) x) = act n (bd X n x)
  vertex : ∀ x : Fin 1 → X, ∃ y : Fin 1 → X, act 0 (basis x) = basis y
end
end ZeroSeminorm.Raw
namespace ZeroSeminorm.Orbit
noncomputable section
open Chain
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] {n : ℕ}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev O (G : Type*) [Group G] (X : Type*) [MulAction G X] (n : ℕ) :=
  Chain (MulAction.orbitRel.Quotient G (Fin (n+1) → X))
def gen (G : Type*) [Group G] {X : Type*} [MulAction G X]
    (x : Fin (n+1) → X) : O G X n :=
  basis (Quotient.mk (MulAction.orbitRel G _) x)
def proj (G : Type*) [Group G] (X : Type*) [MulAction G X] (n : ℕ) :
    Raw.R X n →L[ℝ] O G X n :=
  extend (fun x => gen G x) 1 (fun _ => (norm_basis _).le)
@[simp] theorem proj_basis (x : Fin (n+1) → X) :
    proj G X n (basis x) = gen G x := extend_basis _ _ _ _
theorem proj_push (a : G) (x : Raw.R X n) :
    proj G X n (Raw.push (a • ·) n x) = proj G X n x := by
  have he : (proj G X n).comp (Raw.push (a • ·) n) = proj G X n := by
    apply Chain.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,Raw.push_basis,proj_basis,gen]
    exact congrArg basis (Quotient.sound
      (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨a,rfl⟩)))
  exact DFunLike.congr_fun he x
def descend (G : Type*) [Group G] {X : Type*} [MulAction G X]
    (F : Raw.R X n →L[ℝ] E)
    (h : ∀ a : G, ∀ x, F (Raw.push (a • ·) n x) = F x) : O G X n →L[ℝ] E :=
  let f : MulAction.orbitRel.Quotient G (Fin (n+1) → X) → E :=
    Quotient.lift (fun x => F (basis x)) (by
      intro x y he
      obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp he)
      have hh := h a (basis y)
      rw [Raw.push_basis] at hh
      exact hh)
  extend f ‖F‖ (fun a => Quotient.inductionOn a fun x =>
    (F.le_opNorm (basis x)).trans (by rw [norm_basis,mul_one]))
def bd (G : Type*) [Group G] (X : Type*) [MulAction G X] (n : ℕ) :
    O G X (n+1) →L[ℝ] O G X n :=
  descend G ((proj G X n).comp (Raw.bd X n)) (fun a x => by
    simp only [ContinuousLinearMap.comp_apply,Raw.bd_push,proj_push])
end
end ZeroSeminorm.Orbit
namespace ZeroSeminorm.Bar
noncomputable section
open Chain
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H] {n m : ℕ}
def proj (G : Type*) [Group G] (n : ℕ) : Raw.R G n →L[ℝ] C G n :=
  extend gen 1 (fun _ => (norm_basis _).le)
def descend (F : Raw.R G n →L[ℝ] Raw.R G m) : C G n →L[ℝ] C G m :=
  fromTuple (fun x => proj G m (F (basis x))) ‖(proj G m).comp F‖
    (fun x => (((proj G m).comp F).le_opNorm (basis x)).trans (by rw [norm_basis,mul_one]))
def induced (φ : H →* G) (n : ℕ) : C H n →L[ℝ] C G n :=
  fromTuple (fun x => gen (φ ∘ x)) 1 (fun _ => (norm_gen _).le)
theorem induced_gen (φ : H →* G) (x : Fin (n+1) → H) :
    induced φ n (gen x) = gen (φ ∘ x) := by
  unfold induced
  apply fromTuple_gen
  intro a y
  have he : φ ∘ (fun i => a * y i) = fun i => φ a * (φ ∘ y) i :=
    funext (fun i => map_mul _ _ _)
  rw [he,gen_inv]
theorem induced_bd (φ : H →* G) (x : C H (n+1)) :
    induced φ n (bd H n x) = bd G n (induced φ (n+1) x) := by
  have he : (induced φ n).comp (bd H n) = (bd G n).comp (induced φ (n+1)) := by
    apply gen_ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,induced_gen,bd_gen,map_sum,map_smul]
    rfl
  exact DFunLike.congr_fun he x
structure Averager (G : Type*) [Group G] extends Raw.VertexMap G where
  equivariant : ∀ a : G, ∀ n x, act n (Raw.push (a * ·) n x) = Raw.push (a * ·) n (act n x)
namespace Averager
variable (A : Averager G)
def alt (n : ℕ) : C G n →L[ℝ] C G n := descend (A.act n)
end Averager
end
end ZeroSeminorm.Bar
namespace ZeroSeminorm.Bar
noncomputable section
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H] {n : ℕ}
structure FPS (φ : H →* G) (n : ℕ) where
  A : Averager H
  Θ : (C H n →ₗ[ℝ] ℝ) →ₗ[ℝ] C G n →ₗ[ℝ] ℝ
  restrict : ∀ f, ∃ g : Co H n, ∀ c, Θ f (induced φ n c) - f (A.alt n c) = g c
  bounded : ∀ f : Co H n, ∃ g : Co G n, ∀ c, Θ f.toLinearMap c = g c
  k : ℕ
  tests : Fin k → C H n
  M : ℝ
  nonneg : 0 ≤ M
  estimate : ∀ (f : C H n →ₗ[ℝ] ℝ) (u : Co H (n+1)), (∀ t, f (bd H n t) = u t) →
    ∀ x : Fin (n+2) → G, ‖Θ f (bd G n (gen x))‖ ≤ M * (‖u‖ + ‖fun l => f (tests l)‖)
end
end ZeroSeminorm.Bar
namespace ZeroSeminorm.Bar
noncomputable section
open Cardinal
def Conclusion (G : Type*) [Group G] (n : ℕ) : Prop :=
  𝔠 ≤ Module.rank ℝ (nullSpace (HBound G n)) ∧ ¬ T2Space (HBound G n) ∧
  (Countable G → Module.rank ℝ (nullSpace (HBound G n)) = 𝔠)
end
end ZeroSeminorm.Bar
namespace ZeroSeminorm.Diagonal
noncomputable section
open scoped Classical
section
abbrev I := Fin 3
abbrev Q (B : Type) := I → Bool → B
abbrev C (B : Type) (n : ℕ) := (Fin n → B) → ℝ
variable {B X : Type} {n : ℕ}
def face (t : Fin (n+1) → X) (k : Fin (n+1)) : Fin n → X := t ∘ k.succAbove
def sign {m : ℕ} (i : Fin m) : ℝ := (-1:ℝ)^i.val
def d (f : C X n) : C X (n+1) := fun t => ∑ i, sign i * f (face t i)
end
section
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
variable {n : ℕ} {X : Type}
def parity (σ : P n) : ℝ := ((σ.sign : ℤ) : ℝ)
def alt (f : C X n) := ∀ t (σ : P n), f (t ∘ σ) = parity σ * f t
end
section
variable {B : Type} {n : ℕ} [Group B]
def invariant (f : C B n) := ∀ g t, f (fun k => g * t k) = f t
end
section
variable {E : Type} [Group E] {n : ℕ}
def marked (M : Subgroup E) (f : C E n) := ∀ t a, (∀ k, k ≠ a → t k ∈ M) → f t = 0
end
section
open Monoid.CoprodI
abbrev Multiple (ι E : Type) [Group E] := Monoid.CoprodI (fun _ : ι => E)
abbrev Double (E : Type) [Group E] := Monoid.CoprodI (fun _ : Bool => E)
variable {ι E : Type} [Group E]
abbrev inc (i : ι) : E →* Multiple ι E := of (M := fun _ : ι => E) (i := i)
def embedding (E : Type) [Group E] : E →* Q (Double E) where
  toFun x _ b := inc b x
  map_one' := by funext i b; exact map_one _
  map_mul' a b := by funext i j; exact map_mul _ _ _
end
section
namespace Amalgam
open Monoid.PushoutI
def almost {J : Type} [Group J] (A : Subgroup J) :=
  ∀ v, v ∉ A → {a | a ∈ A ∧ v⁻¹*a*v ∈ A}.Finite
variable {E J H : Type} [Group E] [Group J] [Group H]
def Two (E J : Type) : Bool → Type
  | false => E
  | true => J
instance twoGroup (i : Bool) : Group (Two E J i) := by
  cases i
  · exact ‹Group E›
  · exact ‹Group J›
def diagram (u : H →* E) (v : H →* J) : ∀ i,H →* Two E J i
  | false => u
  | true => v
abbrev join (u : H →* E) (v : H →* J) := Monoid.PushoutI (diagram u v)
def enter (u : H →* E) (v : H →* J) : E →* join u v := of (φ:=diagram u v) false
end Amalgam
end
section
def edge {B : Type} [Group B] (i : I) : B →* Q B where
  toFun x j _ := if j=i then x else 1
  map_one' := by funext j b; simp
  map_mul' x y := by funext j b; by_cases h : j=i <;> simp [h]
variable {E K : Type} [Group E] [Group K] {n : ℕ}
def supBound {X : Type} {m : ℕ} (f : C X m) (D : ℝ) := 0 ≤ D ∧ ∀ t, |f t| ≤ D
def cocycle (f : C E n) := alt f ∧ invariant f ∧ d f = 0
structure SectionLaws (j : E →* K) (T : C E (n+3) → C K (n+3))
    (S : C E (n+2) → C K (n+2)) : Prop where
  inj : Function.Injective j
  maps : ∀ f, cocycle f → cocycle (T f)
  restrict : ∀ f, cocycle f → ∀ t, T f (j ∘ t) = f t
  contract : ∀ f, cocycle f → ∀ D, supBound f D → supBound (T f) D
  marks : ∀ f, cocycle f → ∀ M, marked M f → marked (M.map j) (T f)
  linear : ∀ f g, cocycle f → cocycle g → ∀ r : ℝ, T (r • f + g) = r • T f + T g
  lift : ∀ b, alt b → invariant b → alt (S b) ∧ invariant (S b) ∧ d (S b) = T (d b)
  bounded : ∀ b, alt b → invariant b → ∀ D R, supBound b D → supBound (d b) R →
    ∃ C, supBound (S b) C
end
section
open Amalgam
variable {E K J : Type} [Group E] [Group K] [Group J]
def attach (e : Q (Double E) →* K) (i : I) (v : Double E →* J) :
    Q (Double E) →* join (e.comp (edge i)) v :=
  (enter (e.comp (edge i)) v).comp e
def star {J : I → Type} [∀ i, Group (J i)] (v : ∀ i, Double E →* J i) :=
  attach (attach (attach (MonoidHom.id (Q (Double E))) 0 (v 0)) 1 (v 1)) 2 (v 2)
end
section
variable {E K : Type} [Group E] [Group K]
def ordinaryZero {E : Type} [Group E] {n : ℕ} (u : Bar.HBound E n) :=
  ∃ x : Bar.Z E (n+1), (Bar.B E n).mkQ x = u ∧ x.val ∈ Exact (Bar.bd E n)
def hasSection (j : E →* K) (m : ℕ) :=
  ∃ R : Bar.HBound E m →L[ℝ] Bar.HBound K m, Function.LeftInverse ((Bar.pull j).lift m) R ∧
    (∀ x, ‖R x‖ = ‖x‖) ∧ (∀ x, ordinaryZero x → ordinaryZero (R x))
end
end
end ZeroSeminorm.Diagonal
namespace ZeroSeminorm.Digits
noncomputable section
abbrev Chains (R E : Type) [Zero R] (n : ℕ) := (Fin n → E) →₀ R
variable {E K R : Type} [Group E] [Group K] [CommRing R] {j : E →* K} {n b : ℕ}
def simplex (R : Type) [CommRing R] (x : Fin (n+1) → E) : Chains R E n :=
  Finsupp.single (Bar.normTuple x) 1
def lower (E R : Type) [Group E] [CommRing R] (n : ℕ) : Chains R E (n+1) →ₗ[R] Chains R E n :=
  Finsupp.linearCombination R (fun x : Fin (n+1) → E =>
    ∑ i : Fin (n+2), (-1:R)^i.val • simplex R (Bar.unitTuple x ∘ i.succAbove))
def pushed (R : Type) [CommRing R] (j : E →* K) (n : ℕ) : Chains R E n →ₗ[R] Chains R K n :=
  Finsupp.linearCombination R (fun x : Fin n → E => Finsupp.single (j ∘ x) (1:R))
def homology_injective (j : E →* K) (R : Type) [CommRing R] (n : ℕ) :=
  ∀ x : Chains R E n, (∃ y, lower K R n y = pushed R j n x) → ∃ z, lower E R n z = x
open Bar
def cost (x : C E n) := sInf (Set.range fun y => ‖x - bd E n y‖)
section
variable {G : Type} [Group G]
def deviation (f : G → ℝ) (D : ℝ) : Prop := ∀ x y, |f (x*y) - f x - f y| ≤ D
def homogeneous (f : G → ℝ) : Prop := ∀ x (k : ℕ), f (x^k) = k * f x
def extendsDefect {E : Type} [Group E] (j : E →* G) : Prop :=
  ∀ D f, deviation f D → homogeneous f →
    ∃ g, deviation g D ∧ homogeneous g ∧ ∀ x, g (j x) = f x
def testValues {m : ℕ} (a : Fin m → ℝ) (x : Fin m → G) : Set ℝ :=
  {t | ∃ f, deviation f 1 ∧ homogeneous f ∧ t = (∑ i, a i * f (x i)) / 2}
def isometric {E : Type} [Group E] (j : E →* G) : Prop :=
  ∀ m (a : Fin m → ℝ) (x : Fin m → E), testValues a (j ∘ x) = testValues a x
end
end
end ZeroSeminorm.Digits
namespace ZeroSeminorm.FiniteControl
noncomputable section
def Splits (G : Type) [Group G] : Prop :=
  ∀ (T : Type) [Group T] (p : T →* G), Function.Surjective p →
    p.ker ≤ Subgroup.center T → ∃ s : G →* T, ∀ x, p (s x) = x
def targetFP {A B : Type} [Group A] [Group B] (_ : A →* B) := Group.IsFinitelyPresented B
end
end ZeroSeminorm.FiniteControl
namespace ZeroSeminorm.Cut
noncomputable section
open Digits
section
variable {E H R : Type} [Group H] [CommRing R]
abbrev Map (R E H : Type) [CommRing R] := ∀ n : ℕ, Chains R H n →ₗ[R] Chains R E n
def Natural [Group E] (T : Map R E H) :=
  ∀ n x, T n (lower H R n x) = lower E R n (T (n+1) x)
end
variable {E H : Type} [Group E] [Group H]
def split (j : E →* H) (R : Type) [CommRing R] :=
  ∃ T : Map R E H, Natural T ∧ ∀ n x, T n (pushed R j n x) = x
end
end ZeroSeminorm.Cut
namespace ZeroSeminorm.Obstruction
noncomputable section
open Diagonal
variable {E K J : Type} [Group E] [Group K] [Group J] {n : ℕ}
def averaged (x : Fin (n+1) → E) : Bar.C E n :=
  (Fintype.card (P (n+1)) : ℝ)⁻¹ • ∑ σ : P (n+1), parity σ • Bar.gen (x ∘ σ)
def mark (x y : E) : Bar.C E 2 := averaged ![1,x,x*y] - averaged ![1,y,y*x]
def Expensive (E : Type) [Group E] := ∃ x y : E, Commute x y ∧
  (∃ w, Bar.bd E 2 w = mark x y) ∧ ∃ c : ℝ, 3 < c ∧
    ∀ w, Bar.bd E 2 w = mark x y → c ≤ ‖w‖
abbrev Seq := BoundedContinuousFunction ℕ ℝ
section
open Bar
abbrev pull (u : K →* J) :=
  restrictEH (bd K 2) (bd J 2) (induced u 2) (induced u 3) (induced_bd u)
end
end
end ZeroSeminorm.Obstruction
namespace ZeroSeminorm.Encoding
open Finset
abbrev Rows := ℕ → ℕ → ℤ
abbrev Point := ℤ → ℕ → ℤ × ℤ
structure Data where
  R : ℕ → ℕ
  u : Rows
  r : Rows
  num : ℕ → ℕ
  den : ℕ → ℕ
def dot (v : Rows) (j : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range (j+1), v j i * f i
def margin (D : Data) (v : Rows) (j : ℕ) := ∑ i ∈ range (j+1), |v j i| * (1 + (j:ℤ)*D.R i)
def shift (k : ℤ) (x : Point) : Point := fun t => x (t+k)
def primary (x : Point) (t : ℤ) (i : ℕ) := (x t i).1
def height (x : Point) (t : ℤ) (i : ℕ) := (x t i).2
def bound (D : Data) (x : Point) (j : ℕ) (a b : ℤ) :=
  ((D.den j:ℤ)+1)*|∑ t ∈ Ico a b, dot D.u j (primary x t)| ≤
    D.num j * (b-a) + ((D.den j:ℤ)+1)*margin D D.u j
def valid (D : Data) (x : Point) (t : ℤ) (j : ℕ) :=
  |primary x t j| ≤ D.R j ∧ |height x t j| ≤ margin D D.r j ∧
  height x (t+1) j - height x t j = dot D.r j (primary x t)
def space (D : Data) := {x : Point | (∀ t j, valid D x t j) ∧ ∀ j a b, a ≤ b → bound D x j a b}
def capture (n : ℕ) (x z : Point) :=
  (∀ t ∈ Ico (0:ℤ) n, ∀ i ∈ range n, primary x t i = primary z t i) ∧
  ∀ t ∈ Icc (0:ℤ) n, ∀ i ∈ range n, height x t i = height z t i
def test (D : Data) (n : ℕ) (z : Point) :=
  (∀ t ∈ Ico (0:ℤ) n, ∀ j ∈ range n, valid D z t j) ∧
  (∀ j ∈ range n, |height z n j| ≤ margin D D.r j) ∧
  ∀ j ∈ range n, ∀ a ∈ Icc (0:ℤ) n, ∀ b ∈ Icc a n, bound D z j a b
def decision (D : Data) (n : ℕ) (z : Point) : Decidable (test D n z) := by
  unfold test valid bound
  infer_instance
def accepts (D : Data) (n : ℕ) (z : Point) : Bool := @decide _ (decision D n z)
def eval (v : Rows) (j : ℕ) (y : ℕ → ℝ) := ∑ i ∈ range (j+1), (v j i : ℝ) * y i
def body (D : Data) := {y : ℕ → ℝ | ∀ j, |y j| ≤ D.R j ∧ eval D.r j y = 0 ∧
                                      ((D.den j:ℝ)+1) * |eval D.u j y| ≤ D.num j}
abbrev Pattern := List (ℤ × ℕ × ℤ × ℤ)
def radius (p : Pattern) := ∑ a ∈ p.toFinset, (a.1.natAbs + a.2.1 + 1)
def window (n : ℕ) := ((List.range (n+1)).map Nat.cast : List ℤ).product (List.range n)
def boxes (D : Data) (i : ℕ) :=
  ((Icc (-(D.R i:ℤ)) (D.R i)).sort).product ((Icc (-margin D D.r i) (margin D D.r i)).sort)
def patches (D : Data) : List (ℤ × ℕ) → List Point
  | [] => [fun _ _ => (0,0)]
  | a::l => (patches D l).flatMap fun y => (boxes D a.2).map fun v =>
      fun t i => if (t,i) = a then v else y t i
def occurs (D : Data) (p : Pattern) : Bool :=
  let n := radius p
  (patches D (window (2*n))).any fun y =>
    accepts D (2*n) y && p.all fun a => decide (y (a.1+n) a.2.1 = a.2.2)
end ZeroSeminorm.Encoding
namespace ZeroSeminorm.Encoding
noncomputable section
open Finset MeasureTheory
variable {D : Data} {x : Point}
theorem shift_mem (hx : x ∈ space D) (k : ℤ) : shift k x ∈ space D := by
  constructor
  · intro t j
    have H := hx.1 (t+k) j
    refine ⟨H.1,H.2.1,?_⟩
    change height x (t+1+k) j - height x (t+k) j = _
    rw [add_right_comm t 1 k]
    exact H.2.2
  · intro j a b hab
    have he : ∑ t ∈ Ico a b, dot D.u j (primary (shift k x) t) =
        ∑ t ∈ Ico (a+k) (b+k), dot D.u j (primary x t) := by
      apply sum_bij' (fun t _ => t+k) (fun t _ => t-k) <;>
        intros <;> first | rfl | simp_all only [mem_Ico];omega
    have H := hx.2 j _ _ (add_le_add_left hab k)
    rw [bound,add_sub_add_right_eq_sub] at H
    rw [bound,he];exact H
def advance (D : Data) (k : ℤ) (x : space D) : space D := ⟨shift k x.val,shift_mem x.property k⟩
def column (D : Data) (i : ℕ) (x : space D) : ℝ := primary x.val 0 i
def encoded (D : Data) := {y : ℕ → ℝ | ∃ μ : Measure (space D), IsProbabilityMeasure μ ∧
  MeasurePreserving (advance D 1) μ μ ∧ ∀ i, ∫ x, column D i x ∂μ = y i}
end
end ZeroSeminorm.Encoding
namespace ZeroSeminorm.Words
noncomputable section
open Digits
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
/-- A semidecider, given by a primitive recursive checker with a finite certificate. -/
def CE (p : α → Prop) : Prop := ∃ (T : Type) (_ : Primcodable T) (q : α × T → Prop),
    PrimrecPred q ∧ ∀ x, p x ↔ ∃ t, q (x,t)
noncomputable section
def real {α : Type} (x : α →₀ ℤ) : Chain α :=
  Finsupp.mapRange (fun c : ℤ => (c:ℝ)) (by simp) x
def quotientMap (G : Type) [Group G] (n : ℕ) := (LinearMap.range (lower G ℤ n)).mkQ
def Homology (G : Type) [Group G] (n : ℕ) :=
  Submodule.map (quotientMap G (n+1)) (LinearMap.ker (lower G ℤ n))
abbrev Fraction := ℕ × ℕ
def amount (q : Fraction) : ℝ := q.1 / (q.2+1:ℝ)
end
end
end ZeroSeminorm.Words
namespace ZeroSeminorm.Polar
open Words Filter Topology Encoding
abbrev Form := List ℕ × List ℕ
def evaluate {A : Type*} [AddCommGroup A] (g : ℕ → A) (v : Form) :=
  (v.1.map g).sum - (v.2.map g).sum
def weight (v : Form) (i : ℕ) : ℤ := (v.1.count i : ℤ) - v.2.count i
def inside (v : Form) (j : ℕ) := ∀ i ∈ v.1 ++ v.2, i ≤ j
instance (v : Form) (j : ℕ) : Decidable (inside v j) := by unfold inside;infer_instance
def decode (j : ℕ) : Form × ℕ := (Encodable.decode j.unpair.1).getD default
def row (j : ℕ) : Form := if _ : inside (decode j).1 j then (decode j).1 else ([],[])
def tick (j : ℕ) := (decode j).2
def arrange (b : Form → ℕ → Fraction) (r : Form → ℕ → Bool) : Encoding.Data where
  R i := (b ([i],[]) 0).1 + 1
  u j i := weight (row j) i
  r j i := if r (row j) (tick j) then weight (row j) i else 0
  num j := (b (row j) (tick j)).1
  den j := (b (row j) (tick j)).2
def limits {A : Type*} [AddCommGroup A] (N : AddGroupSeminorm A) (g : ℕ → A)
    (b : Form → ℕ → Fraction) : Prop := ∀ v, Antitone (amount ∘ b v) ∧
  Tendsto (amount ∘ b v) atTop (𝓝 (N (evaluate g v)))
/-- An integral transfer for the observable with coefficients v. -/
def derivative (D : Encoding.Data) (v : Form) (F : Point → ℤ) := ContinuousOn F (space D) ∧
  ∀ x ∈ space D, F (shift 1 x) - F x = evaluate (primary x 0) v
/-- An integral transfer after reduction modulo m. For m = 0 this is
ordinary integral coboundarity. -/
def divisible (D : Encoding.Data) (v : Form) (m : ℕ) :=
  ∃ F : Point → ℤ, ContinuousOn F (space D) ∧
    ∀ x ∈ space D, (m:ℤ) ∣ F (shift 1 x) - F x - evaluate (primary x 0) v
end ZeroSeminorm.Polar
namespace ZeroSeminorm
open Bar Digits
noncomputable section
universe u v w y z
variable {C₀ : Type u} [NormedAddCommGroup C₀] [NormedSpace ℝ C₀]
  {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {C' : Type w} [NormedAddCommGroup C'] [NormedSpace ℝ C']
  {T' : Type y} [NormedAddCommGroup T'] [NormedSpace ℝ T']
  {ι : Type z} [Fintype ι]

/-- A bounded section for exact cohomology under finite-test extension estimates. -/
theorem bounded_section (b : T →L[ℝ] C₀) (b' : T' →L[ℝ] C')
    (i : C₀ →L[ℝ] C') (j : T →L[ℝ] T') (h : ∀ t, i (b t) = b' (j t))
    (Θ : (C₀ →ₗ[ℝ] ℝ) →ₗ[ℝ] C' →ₗ[ℝ] ℝ)
    (restrict : ∀ (f : C₀ →ₗ[ℝ] ℝ) (u : T →L[ℝ] ℝ), (∀ t, f (b t) = u t) →
      ∃ g : C₀ →L[ℝ] ℝ, ∀ t, Θ f (i (b t)) - u t = g (b t))
    (bounded : ∀ f : C₀ →L[ℝ] ℝ, ∃ g : C' →L[ℝ] ℝ, ∀ c, Θ f.toLinearMap c = g c)
    (v : ι → C₀) (M : ℝ) (hM : 0 ≤ M)
    (estimate : ∀ (f : C₀ →ₗ[ℝ] ℝ) (u : T →L[ℝ] ℝ), (∀ t, f (b t) = u t) →
      ∀ t', ‖Θ f (b' t')‖ ≤ M * (‖u‖ + ‖fun l => f (v l)‖) * ‖t'‖) :
    ∃ S : EH b →L[ℝ] EH b', ∀ x, restrictEH b b' i j h (S x) = x := by sorry
/-- A two-generator subgroup containing the doubly diagonal copy. -/
theorem diagonal_embedding (P : Type*) [Group P] [Countable P] :
    ∃ φ : FTwo →* Wreath (Wreath P), ∀ p : P, diag2 P p ∈ φ.range := by sorry
/-- The embedding admits a contractive cochain extension inducing split maps on classes. -/
theorem countable_retract (P : Type*) [Group P] [Countable P] :
    ∃ (φ : FTwo →* Wreath (Wreath P)) (ι : P →* φ.range) (F : CochainMap P φ.range),
      Function.Injective ι ∧
      ∀ n : ℕ, Function.LeftInverse ((pull ι).lift n) (F.lift n) := by sorry
/-- Contractive retraction from the free group, assuming the deflation theorem. -/
theorem free_reduction (P : Type*) [Group P] [Countable P] (n : ℕ) (d : Deflation P n) :
    ∃ (S : HBound P n →L[ℝ] HBound FTwo n) (R : HBound FTwo n →L[ℝ] HBound P n),
      (∀ x, ‖S x‖ ≤ ‖x‖) ∧ (∀ x, ‖R x‖ ≤ ‖x‖) ∧ Function.LeftInverse R S := by sorry
variable {G : Type u} [Group G] {P : Type v} [Group P] {X : Type w} [MulAction P X]
  {H : Type y} [Group H] {n : ℕ}
/-- Independent zero-seminorm classes from Stokes and the level-chain input. -/
theorem cover_classes {b : T →L[ℝ] C₀} (d : CoverData b) : Large (EH b) := by sorry
/-- The cyclic-cover conclusion for a countable free deck action with the geometric input. -/
theorem orbit_dimension [Countable P] [Nonempty X]
    (free : ∀ x : X, Function.Injective fun g : P => g • x)
    (d : CoverData (Orbit.bd P X n)) : Conclusion P n := by sorry
/-- A continuous section on exact bar cohomology from the FPS estimates. -/
theorem section_fps (φ : H →* G) (n : ℕ) (d : FPS φ n) :
    ∃ S : EH (bd H n) →L[ℝ] EH (bd G n), ∀ x,
      restrictEH (bd H n) (bd G n) (induced φ n) (induced φ (n+1)) (induced_bd φ) (S x) = x := by sorry
/-- Theorem F, free quotient case, under the geometric and deflation inputs. -/
theorem free_quotients [Countable P] [Nonempty X]
    (free : ∀ x : X, Function.Injective fun g : P => g • x)
    (d : CoverData (Orbit.bd P X n)) (mz : Deflation P n)
    (π : G →* FTwo) (surj : Function.Surjective π) : Conclusion G n := by sorry
/-- Theorem F, embedded subgroup case, with the additional FPS input. -/
theorem embedded_case [Countable P] [Nonempty X]
    (free : ∀ x : X, Function.Injective fun g : P => g • x)
    (d : CoverData (Orbit.bd P X n)) (mz : Deflation P n)
    (π : H →* FTwo) (surj : Function.Surjective π) (φ : H →* G)
    (fps : FPS φ n) : Conclusion G n := by sorry
open Diagonal
variable {E : Type} [Group E]

/-- Lemma 4.1. Contractive cochain extension preserving marked vanishing and lifting primitives. -/
theorem diagonal_cocycles {J : I → Type} [∀ i, Group (J i)] (v : ∀ i, Double E →* J i)
    (hv : ∀ i, Function.Injective (v i)) (hm : ∀ i, Amalgam.almost (v i).range)
    (hn : 1 ≤ n) : ∃ T S, SectionLaws (n:=n) ((star v).comp (embedding E)) T S := by sorry
/-- Lemma 4.1. Isometric section on full bar cohomology preserving ordinary exactness. -/
theorem diagonal_isometry {J : I → Type} [∀ i, Group (J i)] (v : ∀ i, Double E →* J i)
    (hv : ∀ i, Function.Injective (v i)) (hm : ∀ i, Amalgam.almost (v i).range)
    (hn : 1 ≤ n) : hasSection ((star v).comp (embedding E)) (n+1) := by sorry

/-- Section 7. Two generators with injection for all coefficient rings, real isometry and cohomological section and defect-preserving extension. -/
theorem perfect_compression (E : Type) [Group E] [Countable E] (h : commutator E = ⊤) :
    ∃ K : Type, ∃ _ : Group K, (∃ π : FTwo →* K, Function.Surjective π) ∧
    ∃ j : E →* K, Function.Injective j ∧
      (∀ R : Type, ∀ [CommRing R], ∀ n, homology_injective j R n) ∧
      (∀ n, ∀ x : Bar.C E n, cost (induced j n x) = cost x) ∧
      (∀ n, Diagonal.hasSection j n) ∧ extendsDefect j ∧ isometric j := by sorry
open FiniteControl
/-- Lemma 4.1. Finite presentation of the three-leaf amalgam. -/
theorem diagonal_presentation [Group.FG E] (hE : commutator E = ⊤) (hs : Splits E)
    {J : I → Type} [∀ i, Group (J i)] [∀ i, Group.IsFinitelyPresented (J i)]
    (v : ∀ i, Double E →* J i) : targetFP (star v) := by sorry
/-- Lemma 4.1. Split injections via a retraction of bar chains with arbitrary commutative coefficients. -/
theorem diagonal_homology {J : I → Type} [∀ i, Group (J i)] (v : ∀ i, Double E →* J i)
    (hv : ∀ i, Function.Injective (v i)) (R : Type) [CommRing R] :
    Cut.split ((star v).comp (embedding E)) R := by sorry
/-- Lemma 4.1 and Section 7. Exact preservation of the simplicial seminorm on real bar cycles of degree at least three. -/
theorem diagonal_real_cost {J : Diagonal.I → Type} [∀ i, Group (J i)] (v : ∀ i, Diagonal.Double E →* J i)
    (hv : ∀ i, Function.Injective (v i)) (hm : ∀ i, Diagonal.Amalgam.almost (v i).range)
    (hn : 1 ≤ n) (x : Bar.C E (n+2)) (hx : bd E (n+1) x = 0) :
    cost (induced ((Diagonal.star v).comp (Diagonal.embedding E)) _ x) = cost x := by sorry

/-- Section 7. Two generators with ordinary exactness in degree three for any countable group. -/
theorem arbitrary_compression (E : Type) [Group E] [Countable E] :
    ∃ K : Type, ∃ _ : Group K, (∃ π : FTwo →* K, Function.Surjective π) ∧
    ∃ j : E →* K, Function.Injective j ∧ Diagonal.hasSection j 2 ∧
      ∃ F : Bar.CochainMap E K, (∀ n, Function.LeftInverse ((Bar.pull j).lift n) (F.lift n)) ∧
        ∀ f ∈ Exact (Bar.bd E 2), F.act 3 f ∈ Exact (Bar.bd K 2) := by sorry

/-- Theorem D. Non-effective variant from a single geometrical filling bound. -/
theorem degree_three [Countable E] (hc : Obstruction.Expensive E) :
    ∃ K : Type, ∃ _ : Group K, (∃ π : Digits.FTwo →* K, Function.Surjective π) ∧
      ∃ T : Obstruction.Seq →ₗᵢ[ℝ] EH (Bar.bd K 2), ∀ (a : Obstruction.Seq) (J : Type) [Group J]
        [Group.IsFinitelyPresented J] (u : K →* J) (X : EH (Bar.bd J 2)),
        ‖a‖ ≤ ‖T a - Obstruction.pull u X‖ := by sorry
open Encoding

/-- Lemma 13.1. A compact shift with a Boolean extension test and prescribed invariant-measure averages. -/
theorem shift_encoding (D : Data) : IsCompact (space D) ∧
    (∀ k : ℤ, ∀ x ∈ space D, shift k x ∈ space D) ∧
    (∀ n z, accepts D n z = true ↔ ∃ x ∈ space D, capture n x z) ∧
    encoded D = body D := by sorry
/-- Lemma 13.1. A Boolean test on arbitrary finite patterns. -/
theorem shift_occurrence (D : Data) (p : Pattern) :
    occurs D p = true ↔ ∃ x ∈ space D, ∀ a ∈ p, x a.1 a.2.1 = a.2.2 := by sorry
open Filter Topology Words Polar

/-- Theorem B, necessary conditions for all finitely presented groups. -/
theorem computable_cost (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    (Homology G 0).FG ∧ (Homology G 1).FG ∧ (∀ x : Bar.C G 1, Digits.cost x = 0) ∧
    ∃ c : (n : ℕ) → ℕ → Digits.Chains ℤ G (n+1),
      (∀ n, Set.range (c n) = LinearMap.ker (lower G ℤ n)) ∧
      CE (fun a : ℕ × Form => ∃ y, lower G ℤ (a.1+1) y = evaluate (c a.1) a.2) ∧
      ∃ r : (ℕ × Form) → ℕ → Fraction, Primrec₂ r ∧ ∀ a,
        Antitone (amount ∘ r a) ∧
        Tendsto (amount ∘ r a) atTop (𝓝 (Digits.cost (real (evaluate (c a.1) a.2)))) := by sorry
open Polar
variable {A : Type} [AddCommGroup A]

/-- Strengthened Lemma 13.1. Exact recovery of the seminorm and purity modulo torsion for integer coboundaries. -/
theorem shift_faithful (N : AddGroupSeminorm A) (g : ℕ → A)
    (hom : ∀ (k : ℤ) a, N (k • a) = |(k:ℝ)| * N a)
    (hr : CE (fun v => evaluate g v = 0)) (b : Form → ℕ → Fraction)
    (hb : limits N g b) :
    ∃ r : Form → ℕ → Bool, Primrec₂ r ∧
      ∀ v : Form, IsGreatest ((fun y => evaluate y v) '' encoded (arrange b r)) (N (evaluate g v)) ∧
       ((∃ F, Polar.derivative (arrange b r) v F) ↔ ∃ k : ℤ, k ≠ 0 ∧ k • evaluate g v = 0) ∧
       ((∀ x : A, ∃ u : Form, ∃ d : ℤ, d ≠ 0 ∧ d • (x - evaluate g u) = 0) →
        ∀ m : ℕ, divisible (arrange b r) v m ↔
         ∃ a : A, ∃ k : ℤ, k ≠ 0 ∧ k • (evaluate g v - m • a) = 0) := by
  sorry
end
end ZeroSeminorm
