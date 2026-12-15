module

public import Matrices.PrescribedAmbientTest
public import Matrices.PrescribedMovement
public import Matrices.FlagFrob
public import Matrices.PrescribedParAmbient

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {r : ℕ} (m : Fin r → ℕ) {K : Type} [CommRing K]

def Upper (M : Matrix (BlockIndex m) (BlockIndex m) K) :=
  ∀ i j,j < i → unpackBlock M i j = 0

def BlockData (M : Matrix (BlockIndex m) (BlockIndex m) K) (B : FlagDiagonal m K) :=
  Upper m M ∧ ∀ i, unpackBlock M i i = B i

theorem data_mul {M N : Matrix (BlockIndex m) (BlockIndex m) K}
    {B C : FlagDiagonal m K} (h : BlockData m M B) (h' : BlockData m N C) :
    BlockData m (M*N) (fun i => B i*C i) := by
  have he : unpackBlock (M*N) = blockMul (unpackBlock M) (unpackBlock N) :=
    flattenBlock_injective (by rw [flattenBlock_mul]; rfl)
  unfold BlockData Upper
  rw [he]
  refine ⟨blockMul_upper h.1 h'.1,fun i => ?_⟩
  rw [blockMul_diag h.1 h'.1,h.2,h'.2]

theorem data_map {L : Type} [CommRing L] (φ : K →+* L)
    {M : Matrix (BlockIndex m) (BlockIndex m) K}
    {B : FlagDiagonal m K} (h : BlockData m M B) :
    BlockData m (M.map φ) (fun i => (B i).map φ) := by
  constructor
  · intro i j h'
    ext a b
    change φ (unpackBlock M i j a b) = 0
    rw [h.1 _ _ h']
    exact map_zero φ
  intro i
  change (unpackBlock M i i).map φ = _
  rw [h.2]

theorem data_diag (d : BlockGL m K) :
    BlockData m (blockGL m d).val (fun i => (d i).val) :=
  ⟨blockGL_upper m d,blockGL_diag m d⟩

theorem data_u (u : blockUnipotent m K) :
    BlockData m u.val.val (fun _ => 1) := u.property

theorem data_par (d : BlockGL m K) (u : blockUnipotent m K) :
    BlockData m (blockGL m d * u.val).val (fun i => (d i).val) := by
  have h := data_mul m (data_diag m d) (data_u m u)
  simp only [Matrix.mul_one] at h
  exact h

theorem data_inv_par (d : BlockGL m K) (u : blockUnipotent m K) :
    BlockData m (blockGL m d * u.val).inv (fun i => (d i).inv) := by
  have h := data_mul m (data_u m u⁻¹) (data_diag m d⁻¹)
  simp only [Matrix.one_mul] at h
  exact h

theorem data_conj {M : BMat m} {B : FlagDiagonal m ℚ} (h : BlockData m M B)
    (d : BlockGL m K) (u : blockUnipotent m K) (φ : ℚ →+* K) :
    let G := blockGL m d * u.val
    BlockData m (G.val * M.map φ * G.inv)
      (fun i => (d i).val * (B i).map φ * (d i).inv) :=
  data_mul m (data_mul m (data_par m d u) (data_map m φ h)) (data_inv_par m d u)

theorem test_diagonal {M : BMat m} {B : FlagDiagonal m ℚ} (h : BlockData m M B)
    (g : Layers m) (u : blockUnipotent m RatA) {T : ℝ}
    (ht : AmbientTest T M (parAmbient m g u)) (i : Fin r) :
    LayerTest (B i) T (g i) := by
  have ha := data_conj m h (fun i => (g i).1) (unipotentMap m ratArch u) (algebraMap ℚ ℝ)
  have hf := data_conj m h (fun i => (g i).2) (unipotentMap m ratFinite u) (algebraMap ℚ (FinRing ℚ))
  have hr := ha.2 i
  have hc := hf.2 i
  dsimp only at hr hc
  constructor
  · unfold orb
    rw [Matrix.inv_eq_left_inv (g i).1.inv_val,← hr]
    exact (frob_block_le _ i i).trans ht.1
  unfold FiniteTest
  rw [← hc,finiteIntegral_entries]
  exact fun a b => ht.2 ⟨i,a⟩ ⟨i,b⟩

end
end Matrices.Prescribed
