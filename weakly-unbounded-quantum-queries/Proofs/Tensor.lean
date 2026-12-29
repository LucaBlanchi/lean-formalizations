module

public import Proofs.BatchRatios
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Tensoring one-batch algorithms and reversing orthogonal gates. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {W D A : Type} [Fintype W] [Fintype D] {q r : ℕ}

theorem Gate.bijective (G : Gate W) : Function.Bijective G.act := by
  have inj : Function.Injective G.act := by
    intro x y he
    ext i
    rw [← inner_unit i x,← inner_unit i y,← G.preserve,← G.preserve _ y,he]
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

def Gate.reverse (G : Gate W) : Gate W where
  act := (LinearEquiv.ofBijective G.act G.bijective).symm.toLinearMap
  preserve x y := by
    let e := LinearEquiv.ofBijective G.act G.bijective
    change inner (e.symm x) (e.symm y) = _
    rw [← G.preserve]
    change inner (e (e.symm x)) (e (e.symm y)) = _
    simp

theorem Gate.rev_inner (G : Gate W) (x y : W → ℝ) :
    inner (G.reverse.act x) y = inner x (G.act y) := by
  rw [← G.preserve]
  let e := LinearEquiv.ofBijective G.act G.bijective
  change inner (e (e.symm x)) _ = _
  rw [e.apply_symm_apply]

def Gate.columns (G : Gate W) (D : Type) [Fintype D] : Gate (W × D) where
  act :=
    { toFun := fun u i => G.act (fun j => u (j,i.2)) i.1
      map_add' := by
        intro u v;ext i
        change G.act ((fun j => u (j,i.2))+(fun j => v (j,i.2))) i.1 = _
        rw [map_add];rfl
      map_smul' := by
        intro c u;ext i
        change G.act (c • (fun j => u (j,i.2))) i.1 = _
        rw [map_smul];rfl }
  preserve u v := by
    unfold inner
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (f:=fun i j => u (i,j)*v (i,j))]
    exact sum_congr rfl fun j _ => G.preserve (fun i => u (i,j)) (fun i => v (i,j))

def Gate.change (e : W ≃ D) (G : Gate W) : Gate D where
  act :=
    { toFun := fun u i => G.act (u ∘ e) (e.symm i)
      map_add' := by
        intro u v;ext i
        change G.act (u ∘ e + v ∘ e) _ = _
        rw [map_add];rfl
      map_smul' := by
        intro c u;ext i
        change G.act (c • (u ∘ e)) _ = _
        rw [map_smul];rfl }
  preserve u v := by
    refine (e.symm.sum_comp (fun i => G.act (u ∘ e) i * G.act (v ∘ e) i)).trans ?_
    exact (G.preserve _ _).trans (e.sum_comp fun i => u i*v i)

def tensor (u : W → ℝ) (v : D → ℝ) (i : W × D) := u i.1*v i.2

theorem tensor_norm (u : W → ℝ) (v : D → ℝ) :
    inner (tensor u v) (tensor u v) = inner u u * inner v v := by
  unfold inner tensor
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

theorem columns_tensor (U : Gate W) (u : W → ℝ) (v : D → ℝ) :
    (U.columns D).act (tensor u v) = tensor (U.act u) v := by
  ext i
  change U.act (fun j => u j*v i.2) i.1 = _
  have e : (fun j => u j*v i.2) = v i.2 • u := by ext; simp [mul_comm]
  rw [e,map_smul]
  simp [tensor,mul_comm]

theorem tensor_gates (U : Gate W) (V : Gate D) :
    ∃ G : Gate (W × D), ∀ u v, G.act (tensor u v) = tensor (U.act u) (V.act v) := by
  let e := Equiv.prodComm D W
  refine ⟨(U.columns D).thenGate ((V.columns W).change e),fun u v => ?_⟩
  have flip : tensor (U.act u) v ∘ e = tensor v (U.act u) := by ext; simp [e,tensor,mul_comm]
  change ((V.columns W).change e).act ((U.columns D).act (tensor u v)) = _
  rw [columns_tensor]
  ext i
  change (V.columns W).act (tensor (U.act u) v ∘ e) (e.symm i) = _
  rw [flip,columns_tensor]
  simp [e,tensor,mul_comm]

theorem Batch.free {u : Cube A → W → ℝ} (h : Batch A W q u) (G : Gate W) :
    Batch A W q (fun x => G.act (u x)) := by
  obtain ⟨v,p,U,hv,he⟩ := h
  exact ⟨v,p,U.thenGate G,hv,fun x => congrArg G.act (he x)⟩

theorem Batch.tensor {u : Cube A → W → ℝ} {v : Cube A → D → ℝ}
    (hu : Batch A W q u) (hv : Batch A D r v) :
    Batch A (W × D) (q+r) (fun x => WeakQueries.tensor (u x) (v x)) := by
  obtain ⟨a,p,U,ha,eu⟩ := hu
  obtain ⟨b,t,V,hb,ev⟩ := hv
  obtain ⟨G,he⟩ := tensor_gates U V
  refine ⟨WeakQueries.tensor a b,fun i => Fin.append (p i.1) (t i.2),G,
    by rw [tensor_norm,ha,hb,one_mul],?_⟩
  intro x
  dsimp only
  rw [eu,ev,← he]
  apply congrArg G.act
  ext i
  simp [WeakQueries.tensor,phase,Fin.prod_univ_add,mul_mul_mul_comm]

theorem Batch.change {u : Cube A → W → ℝ} (h : Batch A W q u) (e : W ≃ D) :
    Batch A D q (fun x => u x ∘ e.symm) := by
  obtain ⟨v,p,U,hv,he⟩ := h
  refine ⟨v ∘ e.symm,p ∘ e.symm,U.change e,?_,?_⟩
  · exact (e.symm.sum_comp (fun i => v i*v i)).trans hv
  intro x
  dsimp only
  rw [he]
  ext i
  change U.act _ (e.symm i) = U.act (_ ∘ e) (e.symm i)
  simp [Function.comp_def]

end WeakQueries
