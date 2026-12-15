module

public import Matrices.PrescribedOverlapTsum
public import Matrices.PrescribedMovement
public import Matrices.PrescribedParRight
public import Matrices.PrescribedWindowAt

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2200000
variable {r : ℕ} (m : Fin r → ℕ)

def movedWindow (η : GL (BlockIndex m) ℚ) (d : BlockGL m ℚ) (v : blockUnipotent m ℚ)
    (g : Layers m) (u : blockUnipotent m RatA) :=
  windowAt m η⁻¹ (g * fun i => layerPrincipal _ (d i))
    (adelicUnipotentDiagonal ℚ m d u * unipotentMap m (algebraMap ℚ RatA) v)

theorem movedWindow_eq (η : GL (BlockIndex m) ℚ) (d : BlockGL m ℚ) (v : blockUnipotent m ℚ)
    (g : Layers m) (u : blockUnipotent m RatA) :
    movedWindow m η d v g u = windowAt m ((blockPair m d v) * η⁻¹) g u := by
  unfold movedWindow windowAt blockPair
  rw [parAmbient_upper,parAmbient_diag,adelicJac_principal,map_mul,map_mul]
  simp only [mul_assoc]

variable {α β : Type}

def etaAt (η : α → GL (BlockIndex m) ℚ) (d : β → BlockGL m ℚ) (z : Multipliers m α β) :=
  η z.1 * (blockPair m (d z.2.1) z.2.2)⁻¹

theorem eta_unique {A : α → BMat m} (ha : Function.Injective A)
    (η : α → GL (BlockIndex m) ℚ) {d : β → BlockGL m ℚ} (hd : Function.Injective d)
    (a b : Multipliers m α β)
    (he : rotate m (A a.1) (etaAt m η d a) = rotate m (A b.1) (etaAt m η d b))
    (hf : etaAt m η d a = etaAt m η d b) : a = b := by
  rw [hf] at he
  have hh := ha (rotate_injective m _ he)
  unfold etaAt at hf
  rw [hh] at hf
  obtain ⟨h₁,h₂⟩ := blockPair_injective m (inv_injective (mul_left_cancel hf))
  exact Prod.ext hh (Prod.ext (hd h₁) h₂)

theorem moved_overlap {A : α → BMat m} (ha : Function.Injective A)
    (η : α → GL (BlockIndex m) ℚ) {d : β → BlockGL m ℚ} (hd : Function.Injective d)
    (g : Layers m) (u : blockUnipotent m RatA)
    (V : BMat m → ℝ≥0∞)
    (hV : ∀ a : Multipliers m α β,
      smallAmbient (∑ i,m i) (parAmbient m g u * ambientPrincipal _ (etaAt m η d a)⁻¹) →
      1 ≤ V (rotate m (A a.1) (etaAt m η d a))) :
    (∑' a : Multipliers m α β,movedWindow m (η a.1) (d a.2.1) a.2.2 g u) ≤
      (overlapCost (∑ i,m i) : ℝ≥0∞) * (adelicJac m g * ∑' M,V M) := by
  let f := fun a : Multipliers m α β => movedWindow m (η a.1) (d a.2.1) a.2.2 g u
  have he (a) : f a = windowAt m (etaAt m η d a)⁻¹ g u := by
    simp only [f,etaAt,movedWindow_eq,_root_.mul_inv_rev,inv_inv]
  rw [← ENNReal.tsum_mul_left]
  refine overlap_tsum (Fintype.card_congr (orderedBlockIndex m) |>.trans (Fintype.card_fin _))
    (parAmbient m g u) (etaAt m η d) (fun a => rotate m (A a.1) (etaAt m η d a))
    (eta_unique m ha η hd) f (fun M => adelicJac m g * V M) ?_ ?_
  · intro a h
    rw [← map_inv]
    by_contra hb
    rw [he,windowAt,Set.indicator_of_notMem
      (show _ ∉ {z | smallAmbient (∑ i,m i) z} from hb),mul_zero] at h
    exact h rfl
  intro a
  rw [he,windowAt]
  apply mul_le_mul_right
  by_cases hb : smallAmbient (∑ i,m i)
      (parAmbient m g u * ambientPrincipal _ (etaAt m η d a)⁻¹)
  · rw [Set.indicator_of_mem (show _ ∈ {z | smallAmbient (∑ i,m i) z} from hb)]
    exact hV a hb
  rw [Set.indicator_of_notMem (show _ ∉ {z | smallAmbient (∑ i,m i) z} from hb)]
  exact zero_le

end
end Matrices.Prescribed
