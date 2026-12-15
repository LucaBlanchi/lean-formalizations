module

public import Matrices.FlagEntryLift
public import Matrices.FlagResidueIrred
public import Matrices.Patterns

@[expose] public section


namespace Matrices
open Matrix Polynomial
noncomputable section
variable {r p : ℕ}

def flagLevelEquiv (m : Fin r → ℕ) (i : Fin r) :
    Fin (m i) ≃ {j // flagLevel m j = i} := by
  let f : Fin (m i) → {j // flagLevel m j = i} :=
    fun a => ⟨orderedBlockIndex m ⟨i,a⟩,by simp [flagLevel]⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have hh := (orderedBlockIndex m).injective (congrArg Subtype.val h)
    simpa using hh
  · rintro ⟨j,hj⟩
    obtain ⟨⟨k,b⟩,rfl⟩ := (orderedBlockIndex m).surjective j
    simp [flagLevel] at hj
    subst k
    exact ⟨b,rfl⟩

theorem flagEntry_charpoly (m : Fin r → ℕ) (hm : ∀ i, 0 < m i)
    (γ : GL (Fin (∑ i, m i)) ℤ) (z : FlagEntry (flagLevel m) → ℤ) :
    (flagIntMatrix (flagLevel m) γ z).charpoly =
      ∏ i, (orderedBlocks m (entryMat (flagLevel m) z) i i).charpoly := by
  let A := entryMat (flagLevel m) z
  have ht : A.BlockTriangular (flagLevel m) := by
    intro i j h
    simp [A,entryMat,h.not_ge]
  have hs : Finset.univ.image (flagLevel m) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (flagLevelEquiv m i ⟨0,hm i⟩).property⟩
  change (γ.val * A * (γ⁻¹).val).charpoly = _
  rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,ht.charpoly,hs]
  apply Finset.prod_congr rfl
  intro i _
  exact (Matrix.charpoly_reindex (flagLevelEquiv m i).symm (A.toSquareBlock (flagLevel m) i)).symm

def HasCyclicLabels [Fact p.Prime] (m : Fin r → ℕ) (B : FlagDiagonal m (ZMod p)) : Prop :=
  ∃ v : BlockIndex m → AlgebraicClosure (ZMod p), Function.Injective v ∧
    (∀ i j, aeval (v ⟨i,j⟩) (B i).charpoly = 0) ∧
    (∀ i j, v ⟨i,finRotate (m i) j⟩ = v ⟨i,j⟩ ^ p)

theorem flagEntry_pattern [Fact p.Prime] (m : Fin r → ℕ) (hm : ∀ i, 0 < m i)
    (γ : GL (Fin (∑ i, m i)) ℤ) (B : FlagDiagonal m (ZMod p)) (hb : HasCyclicLabels m B)
    (z : FlagEntry (flagLevel m) → ℤ)
    (hz : ∀ i, (orderedBlocks m (entryMat (flagLevel m) z) i i).map
      (Int.castRingHom (ZMod p)) = B i) :
    HasPattern m ((flagIntMatrix (flagLevel m) γ z).map (Int.castRingHom ℚ)).charpoly true := by
  let A (i) := orderedBlocks m (entryMat (flagLevel m) z) i i
  obtain ⟨v,hv,hr,hc⟩ := hb
  obtain ⟨hi,hp⟩ := cyclic_diagonal_irreducible m hm A v hv
    (fun i j => by rw [show (A i).map _ = B i from hz i]; exact hr i j) hc
  refine ⟨_,fun i => ⟨Matrix.charpoly_monic _,by simp,fun _ => hi i⟩,hp,?_⟩
  simp only [A,Matrix.charpoly_map,flagEntry_charpoly m hm,Polynomial.map_prod]

end
end Matrices
