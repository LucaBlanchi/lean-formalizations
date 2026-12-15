module

public import Matrices.TupleBoxDecay
public import Matrices.FlagEntryLift

@[expose] public section


namespace Matrices
open Matrix
noncomputable section

theorem surjective_density_le {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f)
    (s : Finset A) (t : Finset B) (h : ∀ a ∈ s, f a ∈ t) :
    (s.card : ℝ) / Fintype.card A ≤ (t.card : ℝ) / Fintype.card B := by
  classical
  choose g hg using hf
  let e : ↥s × B → ↥t × A := fun x => (⟨f x.1.val,h _ x.1.property⟩,x.1.val + g x.2)
  have he : Function.Injective e := by
    rintro ⟨⟨a,ha⟩,b⟩ ⟨⟨c,hc⟩,d⟩ h₁
    have h₂ : f a = f c := congrArg (fun y => y.1.val) h₁
    have h₃ : a + g b = c + g d := congrArg Prod.snd h₁
    have h₄ := congrArg f h₃
    rw [map_add,map_add,hg,hg,h₂] at h₄
    obtain rfl := add_left_cancel h₄
    obtain rfl := add_right_cancel h₃
    rfl
  have hh := Fintype.card_le_of_injective e he
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hh

variable {r : ℕ} (m : Fin r → ℕ)

def entryDiagonalMap (p : ℕ) :
    Matrix (FlagEntry (flagLevel m)) Unit (ZMod p) →+ Matrix (TupleCoord m) Unit (ZMod p) where
  toFun x := Matrix.of fun z _ => x ⟨(orderedBlockIndex m ⟨z.1,z.2.1⟩,
    orderedBlockIndex m ⟨z.1,z.2.2⟩),by simp [flagLevel]⟩ ()
  map_zero' := rfl
  map_add' _ _ := rfl

def entryColumn {J : Type*} (x : J → ℤ) := Matrix.of fun j (_ : Unit) => x j

def entryDiagonal (v : FlagEntry (flagLevel m) → ℤ) : FlagDiagonal m ℤ :=
  fun i => orderedBlocks m (entryMat (flagLevel m) v) i i

theorem entryDiagonalMap_cast (p : ℕ) (v : FlagEntry (flagLevel m) → ℤ) :
    entryDiagonalMap m p ((entryColumn v).map (Int.castRingHom (ZMod p))) =
      tupleEquiv m (ZMod p) (fun i => (entryDiagonal m v i).map (Int.castRingHom (ZMod p))) := by
  ext ⟨i,j,l⟩ _
  have hh : flagLevel m (orderedBlockIndex m ⟨i,j⟩) ≤ flagLevel m (orderedBlockIndex m ⟨i,l⟩) :=
    by simp [flagLevel]
  change _ = (Int.castRingHom (ZMod p)) (entryMat (flagLevel m) v
    (orderedBlockIndex m ⟨i,j⟩) (orderedBlockIndex m ⟨i,l⟩))
  rw [entryMat,Matrix.of_apply,dite_eq_left hh]
  rfl

theorem entryDiagonalMap_surjective (p : ℕ) [NeZero p] :
    Function.Surjective (entryDiagonalMap m p) := by
  intro x
  obtain ⟨v,hv⟩ := flagEntry_lift m ((tupleEquiv m (ZMod p)).symm x)
  refine ⟨(entryColumn v).map (Int.castRingHom (ZMod p)),?_⟩
  rw [entryDiagonalMap_cast,← Equiv.eq_symm_apply]
  funext i
  simpa only [entryDiagonal,smul_zero,add_zero] using hv 0 i

def entryBad (σ : ∀ i, Equiv.Perm (Fin (m i))) (p : ℕ) [Fact p.Prime] :
    Finset (Matrix (FlagEntry (flagLevel m)) Unit (ZMod p)) := by
  classical
  exact Finset.univ.filter fun A => entryDiagonalMap m p A ∈ tupleBad σ p

private theorem card_column (J : Type*) [Fintype J] [DecidableEq J] (p : ℕ) [NeZero p] :
    Fintype.card (Matrix J Unit (ZMod p)) = p ^ (Fintype.card J * Fintype.card Unit) := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (J → Unit → ZMod p) = _
  rw [Nat.card_fun,Nat.card_fun,Nat.card_zmod,← pow_mul,mul_comm,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

theorem entryBad_density (σ : ∀ i, Equiv.Perm (Fin (m i))) {p : ℕ} [Fact p.Prime]
    (hp : 2 * (∑ i, m i) ^ 2 ≤ p) :
    ((entryBad m σ p).card : ℝ) / (p:ℝ) ^ (Fintype.card (FlagEntry (flagLevel m)) * Fintype.card Unit)
      ≤ tupleDelta m := by
  classical
  have hh := surjective_density_le _ (entryDiagonalMap_surjective m p)
    (entryBad m σ p) (tupleBad σ p) (fun a ha => (Finset.mem_filter.mp ha).2)
  rw [card_column,card_column,Nat.cast_pow,Nat.cast_pow] at hh
  exact hh.trans (tupleBad_density σ hp)

end
end Matrices
