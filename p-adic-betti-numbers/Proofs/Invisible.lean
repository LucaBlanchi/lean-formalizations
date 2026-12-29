module

public import Proofs.Readout

@[expose] public noncomputable section

namespace PadicBetti.Covers.Letters

open Classical Affine

variable {V T K : Type} [Field K] [AddCommGroup V] [Module K V]
  {L : Letters T} {B : T → Module.End K V} {a h : Module.End K V} {p : ℕ}
  {d : ℕ → ℕ} (hm : Marks B a h p L d)
  (l : Side → List Step)

abbrev primary (l : Side → List Step) : Inputs l := .inl ()

abbrev hidden (l : Side → List Step) (L : Letters T) (B : T → Module.End K V) :=
  LinearMap.ker (Expr.readout (rows L l) B (primary l))

abbrev shifted (d : ℕ → ℕ) (l : Side → List Step) (i : Side) := (l i).map (relabel d)

abbrev auxiliary (a h : Module.End K V) (p : ℕ) (d : ℕ → ℕ) (l : Side → List Step) :=
  LinearMap.ker (a^(p^4)-1) ×
    ((i : Ports (shifted d l)) → LinearMap.ker (portOp a h (shifted d l) i))

variable {N : ℕ} [NeZero (N : K)] (ha : a^N=1) (hh : h^N=1)
include hm ha hh

theorem zero_criterion (f : Inputs l → V) (hf : f (primary l) = 0) :
    f ∈ Expr.sol (rows L l) B ↔
      (pack l K V d f).2.1 ∈ LinearMap.ker (a^(p^4)-1) ∧
        ∀ i, (pack l K V d f).2.2 i ∈ LinearMap.ker (portOp a h (shifted d l) i) := by
  have E : (pack l K V d f).1 = 0 := hf
  rw [rows_spec l hm]
  simp only [E,runs_iff ha hh,map_zero,LinearMap.mem_ker,true_and,implies_true]

omit hm ha hh [NeZero (N : K)] in
def inject (a h : Module.End K V) (p : ℕ) (d : ℕ → ℕ) (l : Side → List Step) :
    auxiliary a h p d l →ₗ[K] (Inputs l → V) where
  toFun x := (pack l K V d).symm (0,x.1.val,fun i => (x.2 i).val)
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext <;> simp
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    congr 1
    ext <;> simp

omit hm ha hh [NeZero (N : K)] in
theorem inject_spec (x : auxiliary a h p d l) :
    pack l K V d (inject a h p d l x) = (0,x.1.val,fun i => (x.2 i).val) :=
  LinearEquiv.apply_symm_apply _ _

def hiddenMap (hm : Marks B a h p L d) (l : Side → List Step)
    (ha : a^N=1) (hh : h^N=1) : auxiliary a h p d l →ₗ[K] hidden l L B where
  toFun x := by
    have H : inject a h p d l x (primary l) = 0 := congrArg Prod.fst (inject_spec l x)
    refine ⟨⟨inject a h p d l x,(zero_criterion hm l ha hh _ H).mpr ?_⟩,H⟩
    rw [inject_spec]
    exact ⟨x.1.property,fun i => (x.2 i).property⟩
  map_add' x y := Subtype.ext (Subtype.ext (map_add (inject a h p d l) x y))
  map_smul' c x := Subtype.ext (Subtype.ext (map_smul (inject a h p d l) c x))

theorem hidden_bijective : Function.Bijective (hiddenMap hm l ha hh) := by
  constructor
  · intro x y he
    have E : inject a h p d l x = inject a h p d l y :=
      congrArg (fun z => z.val.val) he
    have eq := congrArg (pack l K V d) E
    rw [inject_spec,inject_spec] at eq
    exact Prod.ext (Subtype.ext (congrArg (fun z => z.2.1) eq))
      (funext fun i => Subtype.ext (congrArg (fun z => z.2.2 i) eq))
  · intro f
    have E : f.val.val (primary l) = 0 := f.property
    obtain ⟨h₁,h₂⟩ := (zero_criterion hm l ha hh _ E).mp f.val.property
    let x : auxiliary a h p d l := (⟨_,h₁⟩,fun i => ⟨_,h₂ i⟩)
    refine ⟨x,Subtype.ext (Subtype.ext ((pack l K V d).injective ?_))⟩
    change pack l K V d (inject a h p d l x) = _
    rw [inject_spec]
    exact Prod.ext E.symm rfl

theorem hidden_dvd [Module.Finite K V] (r : ℕ)
    (hcut : r ∣ Module.finrank K (LinearMap.ker (a^(p^4)-1)))
    (ha' : r ∣ Module.finrank K (LinearMap.ker (a-1)))
    (hh' : r ∣ Module.finrank K (LinearMap.ker (h-1))) :
    r ∣ Module.finrank K (hidden l L B) := by
  let E := LinearEquiv.ofBijective _ (hidden_bijective hm l ha hh)
  rw [← E.finrank_eq,Module.finrank_prod,Module.finrank_pi_fintype]
  apply dvd_add hcut
  apply Finset.dvd_sum
  intro i _
  unfold portOp
  cases ((shifted d l) i.fst).get i.snd with
  | invert => exact ha'
  | project _ => exact hh'

end PadicBetti.Covers.Letters
