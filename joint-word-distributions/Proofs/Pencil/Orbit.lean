module
public import Proofs.Pencil.Stabilizer
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K : Type} [Field K] {r : ℕ}

abbrev Pair (K : Type) [Field K] (r : ℕ) := Form K (Space K r) × Form K (Space K r)

def pairOf (T : Space K r ≃ₗ[K] Space K r) : Pair K r :=
  (pull T.toLinearMap (A K r), pull T.toLinearMap (B K r))

def Regular (p : Pair K r) := ∃ T, pairOf T = p

theorem same_pair {p q : Pair K r} (hp : Regular p) (hq : Regular q) :
    ∃ T : Space K r ≃ₗ[K] Space K r, iso p.1 q.1 T ∧ iso p.2 q.2 T := by
  obtain ⟨P,rfl⟩ := hp
  obtain ⟨Q,rfl⟩ := hq
  exact ⟨P.trans Q.symm, by simp [iso,pairOf],by simp [iso,pairOf]⟩

theorem same_fibre {T U : Space K r ≃ₗ[K] Space K r} (h : pairOf T = pairOf U) :
    iso (A K r) (A K r) (T.symm.trans U) ∧ iso (B K r) (B K r) (T.symm.trans U) := by
  constructor
  · intro x y
    simpa [pairOf] using (congrArg (fun p => p.1.val (T.symm x) (T.symm y)) h).symm
  · intro x y
    simpa [pairOf] using (congrArg (fun p => p.2.val (T.symm x) (T.symm y)) h).symm

theorem orbit_bound [Finite K] :
    Nat.card (Space K r ≃ₗ[K] Space K r) ≤
      Nat.card {p : Pair K r // Regular p} * ((Nat.card K - 1) * Nat.card K^(2*r)) := by
  let G := Space K r ≃ₗ[K] Space K r
  let M := {p : Pair K r // Regular p}
  let choice (q : M) := q.property.choose
  let a (T : G) : M := ⟨pairOf T,T,rfl⟩
  let b (T : G) : Stab K r :=
    ⟨(choice (a T)).symm.trans T, same_fibre (a T).property.choose_spec⟩
  have inv (T : G) : (choice (a T)).trans (b T).val = T := by ext x <;> simp [b]
  have hi : Function.Injective (fun T => (a T,b T)) := by
    intro T U he
    have hu := Prod.mk.inj he
    calc
      T = (choice (a T)).trans (b T).val := (inv T).symm
      _ = (choice (a U)).trans (b U).val := by rw [hu.1,hu.2]
      _ = U := inv U
  let : Finite (Space K r) := Module.finite_of_finite K
  let : Finite G := Finite.of_injective (fun t : G => (t : Space K r → Space K r)) (fun _ _ h => LinearEquiv.ext (congrFun h))
  let : Finite M := Finite.of_surjective a (fun x => ⟨choice x,Subtype.ext x.property.choose_spec⟩)
  let : Finite (Stab K r) := Finite.of_injective _ encode_injective
  have hh := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod] at hh
  exact hh.trans (Nat.mul_le_mul_left _ stab_bound)

theorem card_aut (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Finite K]
    [FiniteDimensional K V] (n : ℕ) (hn : finrank K V = n) :
    Nat.card (V ≃ₗ[K] V) = ∏ i : Fin n, (Nat.card K ^ n - Nat.card K ^ (i : ℕ)) := by
  let := Fintype.ofFinite K
  let u := (finBasis K V).reindex (finCongr hn)
  let e := (Matrix.GeneralLinearGroup.toLin' u).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K V)
  rw [← Nat.card_congr e.toEquiv,Matrix.card_GL_field,Nat.card_eq_fintype_card (α := K)]

end WordTests.Pencil
