module

public import Matrices.PrescribedTranslatedHeight

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {r n : ℕ} (m : Fin r → ℕ)

def Bands (D : ℝ) (g : Layers m) := ∀ i,(ENNReal.ofReal D)⁻¹ ≤ layerVolume (g i) ∧
  layerVolume (g i) ≤ ENNReal.ofReal D

def BoundedWindow (n : ℕ) (D : ℝ) (η : GL (BlockIndex m) ℚ) :=
  ∀ g u,smallAmbient n (parAmbient m g u * ambientPrincipal _ η⁻¹) → Bands m D g

theorem bounded_diag {D : ℝ} {η : GL (BlockIndex m) ℚ}
    (h : BoundedWindow m n D η) (d : BlockGL m ℚ) :
    BoundedWindow m n D (η * blockGL m d) := by
  intro g u hw i
  rw [_root_.mul_inv_rev,← map_inv,map_mul,← mul_assoc,← parAmbient_diag] at hw
  have hh := h _ _ hw i
  simpa only [Pi.mul_apply,layerVolume_mul,layerVolume_principal,mul_one] using hh

theorem bounded_upper {D : ℝ} {η : GL (BlockIndex m) ℚ}
    (h : BoundedWindow m n D η) (v : blockUnipotent m ℚ) :
    BoundedWindow m n D (η * v.val) := by
  intro g u hw
  rw [_root_.mul_inv_rev,map_mul,← mul_assoc,show v.val⁻¹ = (v⁻¹).val from rfl,
    ← parAmbient_upper] at hw
  exact h _ _ hw

theorem bounded_pair {D : ℝ} {η : GL (BlockIndex m) ℚ}
    (h : BoundedWindow m n D η) (d : BlockGL m ℚ) (v : blockUnipotent m ℚ) :
    BoundedWindow m n D (η * (blockGL m d * v.val)⁻¹) := by
  rw [_root_.mul_inv_rev,← mul_assoc,← map_inv]
  exact bounded_diag m (bounded_upper m h v⁻¹) d⁻¹

def ControlledHeights (D : ℝ) (η : GL (BlockIndex m) ℚ) :=
  ∀ a,1 ≤ rationalHeight (colsFlag m (glReindex (orderedBlockIndex m) η) a) ∧
    rationalHeight (colsFlag m (glReindex (orderedBlockIndex m) η) a) ≤ D

theorem bounded_of_controlled {D : ℝ} {η : GL (BlockIndex m) ℚ}
    (h : ControlledHeights m D η) (hn : ∑ i,m i = n) :
    BoundedWindow m n (detCost n * D) η := by
  let e := orderedBlockIndex m
  obtain ⟨γ,p,had,he,hp⟩ := integral_flag_split m (glReindex e η)
  let q := glReindex e.symm p
  have ht : q.val.BlockTriangular Sigma.fst := by
    intro i j h
    change p.val (e i) (e j) = 0
    exact hp _ _ (by simpa [e,flagLevel] using h)
  obtain ⟨d,u,hd⟩ := block_split m q ht
  have hh : η = translatedFlag m γ * blockGL m d * u.val := by
    have hi : glReindex e.symm (glReindex e η) = η := by
      apply Units.ext
      ext i j
      change η.val (e.symm (e i)) (e.symm (e j)) = _
      simp
    rw [mul_assoc,← hd,← hi,he,map_mul]
    rfl
  rw [hh]
  refine bounded_upper m (bounded_diag m ?_ d) u
  intro g v hw i
  exact translatedFlag_height m γ g v hw _ had h i (by
    rw [← hn]
    exact Finset.single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

end
end Matrices.Prescribed
