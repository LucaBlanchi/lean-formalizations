module

public import Proofs.ComplexTensor
import Mathlib.Tactic.Positivity

/-! Bilinear contraction folds odd chains without changing the complex dimension. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {W D A : Type} [Fintype W] [Fintype D] {q r : ℕ}

abbrev CRun (A W : Type) [Fintype W] := ComplexRun A W (fun _ => True)

theorem ComplexRun.last {v : Cube A → W → ℂ} (h : CRun A W q v) (e : q = r+1) :
    ∃ (a : Cube A → W → ℂ) (p : W → Option A) (U : UnitaryGate W),
      CRun A W r a ∧ ∀ x, v x = U.act (fun i => (address x (p i) : ℂ)*a x i) := by
  induction h with
  | start => omega
  | free _ U ih =>
    obtain ⟨a,p,V,ha,he⟩ := ih e
    exact ⟨a,p,V.thenGate U,ha,fun x => congrArg U.act (he x)⟩
  | query h p _ =>
    cases Nat.succ.inj e
    exact ⟨_,p,UnitaryGate.id _,h,fun _ => rfl⟩

theorem ComplexRun.norm {v : Cube A → W → ℂ} (h : CRun A W q v) (x : Cube A) :
    overlap (v x) (v x) = 1 := (split_inner _ _).symm.trans (h.realify.norm x)

theorem ComplexRun.constant {v : Cube A → W → ℂ} (h : CRun A W 0 v) (x : Cube A) :
    v x = v 0 := congrArg joinState (h.realify.const rfl x 0)

def cunit (j : W) := extendState (unitAt j)

theorem cunit_norm (j : W) : overlap (cunit j) (cunit j) = 1 := by
  rw [cunit,extend_overlap,unit_norm]

def ccontract (u : W × D → ℂ) (v : D → ℂ) : W → ℂ :=
  ∑ j, v j • (fun i => u (i,j))

omit [Fintype W] in
theorem ccontract_apply (u : W × D → ℂ) (v : D → ℂ) (i : W) :
    ccontract u v i = ∑ j, v j*u (i,j) := by simp [ccontract,Finset.sum_apply]

theorem ccontract_columns (U : UnitaryGate W) (u : W × D → ℂ) (v : D → ℂ) :
    ccontract ((U.columns D).act u) v = U.act (ccontract u v) := by
  rw [ccontract,ccontract,map_sum]
  exact sum_congr rfl fun i _ => (map_smul U.act (v i) (fun j => u (j,i))).symm

def cwire (p : W → Option A) (x : Cube A) (v : W → ℂ) (i : W) := address x (p i)*v i

def cbend (U : UnitaryGate W) (p t : W → Option A) (x : Cube A) (i : W × W) :=
  (address x (p i.2):ℂ) * (address x (t i.1):ℂ) * (U.act (cunit i.2) i.1 / (Real.sqrt (Fintype.card W) : ℂ))

theorem cbend_batch [Nonempty W] (U : UnitaryGate W) (p t : W → Option A) :
    complexBatch A (W × W) 2 (cbend U p t) := by
  let c (i : W × W) := U.act (cunit i.2) i.1 / (Real.sqrt (Fintype.card W) : ℂ)
  refine ⟨c,fun i => ![p i.2,t i.1],UnitaryGate.id _,?_,?_⟩
  · have h : (Fintype.card W:ℝ) ≠ 0 := by positivity
    have hh (z : ℂ) :
        (z / (Real.sqrt (Fintype.card W) : ℂ)).re * (z / (Real.sqrt (Fintype.card W) : ℂ)).re +
        (z / (Real.sqrt (Fintype.card W) : ℂ)).im * (z / (Real.sqrt (Fintype.card W) : ℂ)).im =
        (z.re*z.re + z.im*z.im) / (Fintype.card W:ℝ) := by
      simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,div_mul_div_comm,
        Real.mul_self_sqrt (Nat.cast_nonneg _),add_div]
    unfold overlap c
    simp only [Fintype.sum_prod_type,hh]
    rw [sum_comm]
    have eq (j : W) : (∑ i, ((U.act (cunit j) i).re * (U.act (cunit j) i).re +
        (U.act (cunit j) i).im * (U.act (cunit j) i).im) / (Fintype.card W:ℝ)) =
        1 / Fintype.card W := by
      rw [← sum_div]
      exact congrArg (· / (Fintype.card W:ℝ)) ((U.preserve _ _).trans (cunit_norm _))
    simp [eq,h]
  intro x
  funext i
  simp [phase,Fin.prod_univ_succ,cbend,c,UnitaryGate.id]

theorem cexpand_gate (U : UnitaryGate W) (v : W → ℂ) (i : W) :
    U.act v i = ∑ j, v j*U.act (cunit j) i := by
  have e : v = ∑ j, v j • cunit j := by funext i;simp [Finset.sum_apply,cunit,extendState,unitAt,apply_ite Complex.ofReal]
  conv => lhs;rw [e,map_sum]
  simp [Finset.sum_apply]

theorem cbend_ccontract (U : UnitaryGate W) (p t : W → Option A) (x : Cube A)
    (u : W × D → ℂ) (v : D → ℂ) :
    ccontract (ctensor (cbend U p t x) v ∘ (Equiv.prodAssoc W W D).symm) u =
    ((Real.sqrt (Fintype.card W) : ℂ))⁻¹ • cwire t x (U.act (cwire p x (ccontract u v))) := by
  funext i
  simp only [ccontract_apply,Fintype.sum_prod_type,ctensor,cbend,Function.comp_apply,
    Equiv.prodAssoc_symm_apply,Pi.smul_apply,smul_eq_mul,cwire]
  rw [cexpand_gate]
  simp only [cwire,ccontract_apply,mul_sum,sum_mul]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

theorem cbatch_one {u : Cube A → W → ℂ} (h : CRun A W 1 u) : complexBatch A W 1 u := by
  obtain ⟨v,p,U,hv,he⟩ := ComplexRun.last h rfl
  refine ⟨v 0,fun i _ => p i,U,hv.norm _,fun x => ?_⟩
  rw [he,hv.constant x]
  simp [phase]

theorem cfold_run [Nonempty W] {u : Cube A → W → ℂ} (h : CRun A W (2*q+1) u) :
    ∃ (T : Type) (_ : Fintype T) (a : Cube A → W × T → ℂ) (b : Cube A → T → ℂ),
      complexBatch A (W × T) (q+1) a ∧ complexBatch A T q b ∧
      ∀ x, ccontract (a x) (b x) = (((Real.sqrt (Fintype.card W) : ℂ))⁻¹ ^ q) • u x := by
  induction q generalizing u with
  | zero =>
    let e : W ≃ W × Unit := (Equiv.prodPUnit W).symm
    refine ⟨Unit,inferInstance,_,fun _ _ => 1,(cbatch_one h).change e,?_,?_⟩
    · exact ⟨fun _ => 1,fun _ _ => none,UnitaryGate.id _,by simp [overlap],by intro x;funext i;simp [UnitaryGate.id,phase]⟩
    intro x;funext i
    simp [ccontract_apply,e]
  | succ q ih =>
    obtain ⟨v,t,V,hv,he⟩ := ComplexRun.last h (r:=2*q+2) (by omega)
    obtain ⟨w,p,U,hw,hf⟩ := ComplexRun.last hv rfl
    obtain ⟨T,inst,a,b,ha,hb,hc⟩ := ih hw
    have hh := ((cbend_batch U p t).ctensor hb).change (Equiv.prodAssoc W W T)
    rw [show 2+q=q+1+1 by omega] at hh
    refine ⟨W × T,inferInstance,_,a,hh.free (V.columns _),ha,?_⟩
    intro x
    rw [ccontract_columns,cbend_ccontract,hc,he,hf,pow_succ',mul_smul]
    have move (t : W → Option A) (c : ℂ) (v : W → ℂ) : cwire t x (c • v) = c • cwire t x v := by
      funext i
      simp [cwire,mul_left_comm]
    rw [move,map_smul V.act,map_smul U.act,move,map_smul V.act]
    rfl

end WeakQueries
