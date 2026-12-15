module

public import Matrices.PrescribedOverlap

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {r : ℕ} (m : Fin r → ℕ)

def parAmbient (g : Layers m) (u : blockUnipotent m RatA) : Ambient (BlockIndex m) :=
  (blockGL m (fun i => (g i).1) * (unipotentMap m ratArch u).val,
    blockGL m (fun i => (g i).2) * (unipotentMap m ratFinite u).val)

theorem parAmbient_arch (g : DiagGroup m) (d : ∀ i,FiniteAdelicGL ℚ (m i))
    (X : FlagShears m) (y : UnipotentCoordinates m (FinRing ℚ)) :
    (parAmbient m (layersJoin m (g,d)) (uJoin m (X,y))).1.val =
      parPoint m (diagVal m g) X := by
  simp only [parAmbient,uJoin_arch]
  rfl

theorem upper_integral {y : UnipotentCoordinates m (FinRing ℚ)} (hy : y ∈ compactUpper m) :
    let u := (unipotentFromCoordinates m (FinRing ℚ) y).val
    IntegralEntries u.val ∧ IntegralEntries u.inv := by
  have he (p : UpperPair r) (i j) : y p i j ∈ finInt ℚ :=
    hy p (Set.mem_univ _) i (Set.mem_univ _) j (Set.mem_univ _)
  let Y : UnipotentCoordinates m (finInt ℚ) :=
    fun p => Matrix.of fun i j => ⟨y p i j,he p i j⟩
  have hu : unipotentFromCoordinates m (FinRing ℚ) y =
      unipotentMap m (finInt ℚ).subtype (unipotentFromCoordinates m (finInt ℚ) Y) := by
    rw [unipotentMap_fromCoords]
    rfl
  rw [hu]
  let U := (unipotentFromCoordinates m (finInt ℚ) Y).val
  exact ⟨fun i j => (U.val i j).property,fun i j => (U.inv i j).property⟩

theorem diagonal_integral {d : ∀ i,FiniteAdelicGL ℚ (m i)}
    (hd : ∀ i j k,(d i).val j k ∈ finInt ℚ) :
    IntegralEntries (blockGL m d).val := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i=j
  · subst j
    change unpackBlock (blockGL m d).val i i a b ∈ finInt ℚ
    rw [blockGL_diag]
    exact hd _ _ _
  rw [show (blockGL m d).val ⟨i,a⟩ ⟨j,b⟩ = 0 from
    blockDiagonal'_apply_ne (fun i => (d i).val) a b h]
  exact (finInt ℚ).zero_mem

theorem parAmbient_integral (g : DiagGroup m) (d : ∀ i,FiniteAdelicGL ℚ (m i))
    (hd : d ∈ compactDiag m) (X : FlagShears m) (y : UnipotentCoordinates m (FinRing ℚ))
    (hy : y ∈ compactUpper m) :
    let h := (parAmbient m (layersJoin m (g,d)) (uJoin m (X,y))).2
    IntegralEntries h.val ∧ IntegralEntries h.inv := by
  have hu := upper_integral m hy
  have h1 := diagonal_integral m (d:=d) fun i =>
    (finiteIntegral_entries _).mp (hd i (Set.mem_univ _)).1
  have h2 := diagonal_integral m (d:=d⁻¹) fun i =>
    (finiteIntegral_entries _).mp (hd i (Set.mem_univ _)).2
  simp only [parAmbient,uJoin_finite]
  exact ⟨h1.mul hu.1,hu.2.mul h2⟩

end
end Matrices.Prescribed
