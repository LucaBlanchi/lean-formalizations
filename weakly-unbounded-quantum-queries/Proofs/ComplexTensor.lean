module

public import Proofs.Realification
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! Complex gates and one-batch tensor products for the exact dimension bound. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical ComplexConjugate

variable {W D A : Type} [Fintype W] [Fintype D] {q r : ℕ}

theorem overlap_split (u v : W → ℂ) : overlap u v =
    ∑ i, (conj (u i) * v i).re := by simp [overlap]

theorem overlap_tensor (u : W → ℂ) (v : D → ℂ) :
    overlap (fun i : W × D => u i.1 * v i.2) (fun i => u i.1 * v i.2) =
      overlap u u * overlap v v := by
  unfold overlap
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re,Complex.mul_im]
  ring

theorem UnitaryGate.bijective (G : UnitaryGate W) : Function.Bijective G.act := by
  have inj : Function.Injective G.act := by
    intro x y he
    have e : G.realify.act (splitState x) = G.realify.act (splitState y) :=
      congrArg splitState he
    exact congrArg joinState (G.realify.bijective.1 e)
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

def UnitaryGate.reverse (G : UnitaryGate W) : UnitaryGate W where
  act := (LinearEquiv.ofBijective G.act G.bijective).symm.toLinearMap
  preserve x y := by
    let e := LinearEquiv.ofBijective G.act G.bijective
    change overlap (e.symm x) (e.symm y) = _
    rw [← G.preserve]
    change overlap (e (e.symm x)) (e (e.symm y)) = _
    simp

theorem UnitaryGate.rev_inner (G : UnitaryGate W) (x y : W → ℂ) :
    overlap (G.reverse.act x) y = overlap x (G.act y) := by
  rw [← G.preserve]
  let e := LinearEquiv.ofBijective G.act G.bijective
  change overlap (e (e.symm x)) _ = _
  rw [e.apply_symm_apply]

def UnitaryGate.id (W : Type) [Fintype W] : UnitaryGate W :=
  ⟨LinearMap.id,fun _ _ => rfl⟩

def UnitaryGate.thenGate (U V : UnitaryGate W) : UnitaryGate W :=
  ⟨V.act.comp U.act,fun u v => by rw [LinearMap.comp_apply,LinearMap.comp_apply,
    V.preserve,U.preserve]⟩

def conjState (u : W → ℂ) := fun i => conj (u i)

theorem overlap_conj (u v : W → ℂ) :
    overlap (conjState u) (conjState v) = overlap u v := by simp [overlap,conjState]

def UnitaryGate.conjugate (U : UnitaryGate W) : UnitaryGate W where
  act :=
    { toFun := fun u => conjState (U.act (conjState u))
      map_add' := by
        intro u v
        have h (a b : W → ℂ) : conjState (a+b) = conjState a + conjState b := by
          funext i; simp [conjState]
        rw [h,map_add,h]
      map_smul' := by
        intro c u
        have h (a : W → ℂ) (t : ℂ) : conjState (t • a) = conj t • conjState a := by
          funext i; simp [conjState]
        rw [h,map_smul,h]
        simp }
  preserve u v := by
    change overlap (conjState _) (conjState _) = _
    rw [overlap_conj,U.preserve,overlap_conj]

theorem complexBatch.conjugate {u : Cube A → W → ℂ} (h : complexBatch A W q u) :
    complexBatch A W q (fun x => conjState (u x)) := by
  obtain ⟨v,p,U,hv,he⟩ := h
  refine ⟨conjState v,p,U.conjugate,by rwa [overlap_conj],fun x => ?_⟩
  dsimp only
  rw [he]
  change _ = conjState (U.act (conjState _))
  apply congrArg conjState
  apply congrArg U.act
  funext i
  simp [conjState]

def UnitaryGate.columns (G : UnitaryGate W) (D : Type) [Fintype D] : UnitaryGate (W × D) where
  act :=
    { toFun := fun u i => G.act (fun j => u (j,i.2)) i.1
      map_add' := by
        intro u v;funext i
        change G.act ((fun j => u (j,i.2))+(fun j => v (j,i.2))) i.1 = _
        rw [map_add];rfl
      map_smul' := by
        intro c u;funext i
        change G.act (c • (fun j => u (j,i.2))) i.1 = _
        rw [map_smul];rfl }
  preserve u v := by
    unfold overlap
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
    conv => rhs; rw [sum_comm]
    exact sum_congr rfl fun j _ => G.preserve (fun i => u (i,j)) (fun i => v (i,j))

def UnitaryGate.change (e : W ≃ D) (G : UnitaryGate W) : UnitaryGate D where
  act :=
    { toFun := fun u i => G.act (u ∘ e) (e.symm i)
      map_add' := by
        intro u v;funext i
        change G.act (u ∘ e + v ∘ e) _ = _
        rw [map_add];rfl
      map_smul' := by
        intro c u;funext i
        change G.act (c • (u ∘ e)) _ = _
        rw [map_smul];rfl }
  preserve u v := by
    refine (e.symm.sum_comp (fun i => (G.act (u ∘ e) i).re * (G.act (v ∘ e) i).re +
      (G.act (u ∘ e) i).im * (G.act (v ∘ e) i).im)).trans ?_
    exact (G.preserve _ _).trans (e.sum_comp fun i => (u i).re * (v i).re + (u i).im * (v i).im)

def ctensor (u : W → ℂ) (v : D → ℂ) (i : W × D) := u i.1*v i.2

theorem ctensor_norm (u : W → ℂ) (v : D → ℂ) :
    overlap (ctensor u v) (ctensor u v) = overlap u u * overlap v v :=
  overlap_tensor u v

theorem columns_ctensor (U : UnitaryGate W) (u : W → ℂ) (v : D → ℂ) :
    (U.columns D).act (ctensor u v) = ctensor (U.act u) v := by
  funext i
  change U.act (fun j => u j*v i.2) i.1 = _
  have e : (fun j => u j*v i.2) = v i.2 • u := by funext j; simp [mul_comm]
  rw [e,map_smul]
  simp [ctensor,mul_comm]

theorem ctensor_gates (U : UnitaryGate W) (V : UnitaryGate D) :
    ∃ G : UnitaryGate (W × D), ∀ u v, G.act (ctensor u v) = ctensor (U.act u) (V.act v) := by
  let e := Equiv.prodComm D W
  refine ⟨(U.columns D).thenGate ((V.columns W).change e),fun u v => ?_⟩
  have flip : ctensor (U.act u) v ∘ e = ctensor v (U.act u) := by funext j; simp [e,ctensor,mul_comm]
  change ((V.columns W).change e).act ((U.columns D).act (ctensor u v)) = _
  rw [columns_ctensor]
  funext i
  change (V.columns W).act (ctensor (U.act u) v ∘ e) (e.symm i) = _
  rw [flip,columns_ctensor]
  simp [e,ctensor,mul_comm]

theorem complexBatch.free {u : Cube A → W → ℂ} (h : complexBatch A W q u) (G : UnitaryGate W) :
    complexBatch A W q (fun x => G.act (u x)) := by
  obtain ⟨v,p,U,hv,he⟩ := h
  exact ⟨v,p,U.thenGate G,hv,fun x => congrArg G.act (he x)⟩

theorem complexBatch.ctensor {u : Cube A → W → ℂ} {v : Cube A → D → ℂ}
    (hu : complexBatch A W q u) (hv : complexBatch A D r v) :
    complexBatch A (W × D) (q+r) (fun x => WeakQueries.ctensor (u x) (v x)) := by
  obtain ⟨a,p,U,ha,eu⟩ := hu
  obtain ⟨b,t,V,hb,ev⟩ := hv
  obtain ⟨G,he⟩ := ctensor_gates U V
  refine ⟨WeakQueries.ctensor a b,fun i => Fin.append (p i.1) (t i.2),G,
    by rw [ctensor_norm,ha,hb,one_mul],?_⟩
  intro x
  dsimp only
  rw [eu,ev,← he]
  apply congrArg G.act
  funext i
  simp [WeakQueries.ctensor,phase,Fin.prod_univ_add,mul_mul_mul_comm]

theorem complexBatch.change {u : Cube A → W → ℂ} (h : complexBatch A W q u) (e : W ≃ D) :
    complexBatch A D q (fun x => u x ∘ e.symm) := by
  obtain ⟨v,p,U,hv,he⟩ := h
  refine ⟨v ∘ e.symm,p ∘ e.symm,U.change e,?_,?_⟩
  · exact (e.symm.sum_comp (fun i => (v i).re * (v i).re + (v i).im * (v i).im)).trans hv
  intro x
  dsimp only
  rw [he]
  funext i
  change U.act _ (e.symm i) = U.act (_ ∘ e) (e.symm i)
  simp [Function.comp_def]

end WeakQueries
