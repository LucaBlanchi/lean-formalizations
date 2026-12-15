module

public import Matrices.TwistedMatrix
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section


open Matrix Polynomial Module
namespace Matrices

variable {I : Type*} {k : I → ℕ} {p : ℕ} [Fact p.Prime]

/-- Joint local Frobenius type, with distinct roots across all blocks. -/
def FrobeniusTuple (σ : ∀ i, Equiv.Perm (Fin (k i)))
    (A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (ZMod p)) : Prop :=
  ∃ v : (Σ i, Fin (k i)) → AlgebraicClosure (ZMod p), Function.Injective v ∧
    (∀ i j, aeval (v ⟨i,j⟩) (A i).charpoly = 0) ∧ (∀ i j, v ⟨i,σ i j⟩ = v ⟨i,j⟩ ^ p)

def blockPerm (σ : ∀ i, Equiv.Perm (Fin (k i))) : Equiv.Perm (Σ i, Fin (k i)) :=
  Equiv.sigmaCongrRight σ

theorem blockPerm_pow (σ : ∀ i, Equiv.Perm (Fin (k i))) (m : ℕ) (i : I) (j : Fin (k i)) :
    (blockPerm σ ^ m) ⟨i,j⟩ = ⟨i,(σ i ^ m) j⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih]
    rfl

variable {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K] [Finite K]

abbrev FrameMark (p n : ℕ) := (Fin n → ZMod p) × (Fin n → Fin n)

theorem tuple_encoding (σ : ∀ i, Equiv.Perm (Fin (k i))) :
    Nonempty ((TwistedLabels p (blockPerm σ) K × (∀ i, TwistedFrame p (σ i) K)) ↪
      {A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (ZMod p) // FrobeniusTuple σ A} ×
        (∀ i, FrameMark p (k i))) := by
  classical
  choose e he using fun i => frame_encoding (p := p) (K := K) (σ i)
  let X := TwistedLabels p (blockPerm σ) K × (∀ i, TwistedFrame p (σ i) K)
  let v (x : X) (i : I) : TwistedLabels p (σ i) K :=
    ⟨⟨fun j => x.1.val.val ⟨i,j⟩, fun j => x.1.val.property ⟨i,j⟩⟩,
      fun _ _ h => by simpa using x.1.property h⟩
  let a (x : X) (i : I) := e i (v x i, x.2 i)
  let ρ : K →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  have ha (x : X) : FrobeniusTuple σ (fun i => (a x i).1) := by
    refine ⟨ρ ∘ x.1.val.val, ρ.injective.comp x.1.property, fun i j => ?_, fun i j => ?_⟩
    · simp only [Function.comp_apply, aeval_algHom_apply]
      exact (congrArg ρ (he i (v x i,x.2 i) j)).trans (map_zero ρ)
    · exact (congrArg ρ (x.1.val.property ⟨i,j⟩)).trans (map_pow ρ _ _)
  let u (x : X) := (⟨fun i => (a x i).1,ha x⟩ :
    {A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (ZMod p) // FrobeniusTuple σ A})
  refine ⟨⟨fun x => (u x, fun i => (a x i).2), ?_⟩⟩
  intro x y h
  have heq (i : I) : (v x i,x.2 i) = (v y i,y.2 i) := by
    apply (e i).injective
    exact Prod.ext (congrFun (congrArg Subtype.val (Prod.mk.inj h).1) i)
      (congrFun (Prod.mk.inj h).2 i)
  refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (funext fun i => (Prod.mk.inj (heq i)).2)
  funext z
  obtain ⟨i,j⟩ := z
  exact congrArg (fun z => z.val.val j) (Prod.mk.inj (heq i)).1


/-- A positive, uniform density for every prescribed tuple of permutations.
All roots across all blocks are required to be distinct. -/
theorem frobenius_density [Fintype I] (σ : ∀ i, Equiv.Perm (Fin (k i)))
    (hp : 2 * (∑ i, k i) ^ 2 ≤ p) :
    p ^ (∑ i, k i ^ 2) ≤ (2 ^ (Fintype.card I + 1) * ∏ i, k i ^ k i) *
      Nat.card {A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (ZMod p) // FrobeniusTuple σ A} := by
  classical
  let m := orderOf (blockPerm σ)
  let L := GaloisField p m
  have hm : finrank (ZMod p) L = m := GaloisField.finrank p (orderOf_pos _).ne'
  have hs : blockPerm σ ^ finrank (ZMod p) L = 1 := by rw [hm]; exact pow_orderOf_eq_one _
  have hi (i : I) : σ i ^ finrank (ZMod p) L = 1 := by
    ext j : 1
    have he := blockPerm_pow σ (finrank (ZMod p) L) i j
    rw [hs] at he
    simpa using he.symm
  have hl : p ^ (∑ i, k i) ≤ 2 * Nat.card (TwistedLabels p (blockPerm σ) L) := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      twisted_distinct_card hs (by simpa using hp)
  have hpi (i : I) : 2 * k i ≤ p := by
    have h := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact le_trans (Nat.mul_le_mul_left _ (h.trans (Nat.le_self_pow (by decide) _))) hp
  have hr : p ^ (∑ i, k i ^ 2) ≤
      2 ^ Fintype.card I * Nat.card (∀ i, TwistedFrame p (σ i) L) := by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i _
    simpa using twisted_frame_card (hi i) (by simpa using hpi i)
  have hc := Nat.card_le_card_of_injective _ (tuple_encoding (p := p) (K := L) σ).some.injective
  have hmark : Nat.card (∀ i, FrameMark p (k i)) =
      p ^ (∑ i, k i) * ∏ i, k i ^ k i := by
    rw [Nat.card_pi]
    simp only [FrameMark, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
      Nat.card_fin, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Nat.card_prod, Nat.card_prod, hmark] at hc
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Fact.out : p.Prime).pos (∑ i, k i))
  refine (Nat.mul_le_mul hl hr).trans ?_
  rw [show ∀ x y : ℕ, 2 * x * (2 ^ Fintype.card I * y) =
      2 ^ (Fintype.card I + 1) * (x * y) from fun x y => by rw [pow_succ]; ac_rfl]
  exact (Nat.mul_le_mul_left _ hc).trans_eq (by ring)

end Matrices
