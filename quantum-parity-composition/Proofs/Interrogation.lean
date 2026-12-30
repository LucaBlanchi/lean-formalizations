module

public import Proofs.Parallel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single batch identifies an n-bit input except for the binomial tail. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Readout
open Finset Code
open scoped Classical
variable {A W : Type} [Fintype W] [Fintype A] {q n : ℕ}

def signs (f : W → Bool) : Gate W where
  act :=
    { toFun := fun v i => sign (f i)*v i
      map_add' := by intros;ext;simp [mul_add]
      map_smul' := by intros;ext;simp [mul_left_comm] }
  preserve u v := by
    refine sum_congr rfl fun i _ => ?_
    change sign (f i)*u i * (sign (f i)*v i) = _
    rw [mul_mul_mul_comm,sign_mul,one_mul]

theorem signs_twice (f : W → Bool) (v : Vec W) :
    (signs f).act ((signs f).act v) = v := by ext;simp [signs,←mul_assoc]

theorem read (f : W → Bool) (v : Vec W) (hv : inner v v = 1) (i : W) :
    2 * (v i)^2 - 1 ≤ sign (f i) * inner v ((signs f).act v) := by
  rw [sub_le_iff_le_add,←hv]
  simp only [inner,mul_sum,←sum_add_distrib,signs,LinearMap.coe_mk,AddHom.coe_mk]
  let g (j : W) := sign (f i) * (v j * (sign (f j)*v j)) + v j * v j
  have hh (j) : 0 ≤ g j := by
    unfold g
    cases f i <;> cases f j <;> simp <;> nlinarith [sq_nonneg (v j)]
  have he : 2*(v i)^2 = g i := by unfold g;cases f i <;>simp <;> ring
  exact he.le.trans (single_le_sum (f:=g) (fun _ _ => hh _) (mem_univ i))

def full (x : Cube A) (s : Finset A) := (√((2:ℝ)^Fintype.card A))⁻¹ * mask s x

theorem full_inner (x y : Cube A) : inner (full x) (full y) = if x=y then 1 else 0 := by
  let c := √((2:ℝ)^Fintype.card A)
  have hc : c*c = 2^Fintype.card A := Real.mul_self_sqrt (by positivity)
  change ∑ s,c⁻¹ * mask s x * (c⁻¹ * mask s y) = _
  simp only [mul_mul_mul_comm c⁻¹ _ c⁻¹,←mul_sum,←mul_inv,hc,delta]
  split <;> simp

theorem recognize (f : Cube A → Bool) (s : W → Finset A) (a : Vec W) (ha : inner a a = 1)
    (hs : ∀ i,#(s i) ≤ q) (e : W ≃ Finset A) (ε : ℝ)
    (he : ∀ x,1-ε ≤ inner (fun i => full x (e i)) (batch s x a) ^ 2) :
    parallel f ε q := by
  let d : Cube A ≃ W := (Fintype.equivOfCardEq (by simp [Cube,Fintype.card_finset]) :
    Cube A ≃ Finset A).trans e.symm
  have h : Moment.gram (fun x i => full x (e i)) = Moment.gram (fun x => basis (d x)) := by
    ext x y
    change ∑ i,full x (e i)*full y (e i) = _
    rw [e.sum_comp (fun j => full x j*full y j)]
    change inner (full x) (full y) = inner (basis (d x)) (basis (d y))
    rw [full_inner,basis_left]
    simp [basis]
  obtain ⟨G,hG⟩ := Moment.align _ _ h
  let M := (G.thenGate (signs (f ∘ d.symm))).thenGate G.reverse
  refine ⟨W,inferInstance,s,a,M,hs,ha,fun v => ?_,fun x => ?_⟩
  · simp [M,Gate.thenGate,signs_twice]
  have hn := (batch_circuit s hs).norm x a
  have hb := read (f ∘ d.symm) _ ((G.preserve _ _).trans (hn.trans ha)) (d x)
  rw [Function.comp_apply,d.symm_apply_apply,←basis_left (d x) (G.act (batch s x a)),←hG,G.preserve,
    G.adjoint] at hb
  exact le_trans (by linarith [he x]) hb

theorem upper (q : ℕ) (f : Cube (Fin n) → Bool) : parallel f (tail n q) q := by
  let T : Finset (Finset (Fin n)) := {s | #s ≤ q}
  let s (i : Finset (Fin n)) := if i ∈ T then i else ∅
  let a (i) := if i ∈ T then (√(#T:ℝ))⁻¹ else 0
  have hp : (0:ℝ) < #T := by exact_mod_cast card_pos.mpr (show T.Nonempty from ⟨∅,by simp [T]⟩)
  have ha : inner a a = 1 := by
    simp only [inner,a,ite_mul,mul_ite,mul_zero,zero_mul,
      ←mul_inv,Real.mul_self_sqrt hp.le]
    simp [hp.ne']
  have hs (i) : #(s i) ≤ q := by unfold s;split <;>simp_all [T]
  apply recognize f s a ha hs (Equiv.refl _)
  intro x
  let c := √((2:ℝ)^n)
  let d := √(#T:ℝ)
  have hc : c*c = 2^n := Real.mul_self_sqrt (by positivity)
  have hd : d*d = #T := Real.mul_self_sqrt hp.le
  have h : inner (fun i => full x ((Equiv.refl _) i)) (batch s x a) = #T * (c⁻¹*d⁻¹) := by
    have e (i) : full x i * batch s x a i = if i ∈ T then c⁻¹*d⁻¹ else 0 := by
      by_cases h : i ∈ T
      · simp only [full,Fintype.card_fin,batch,s,a,h,ite_true,c,d]
        rw [mul_comm (mask i x) (√(#T:ℝ))⁻¹,mul_mul_mul_comm,square,mul_one]
      simp [batch,a,h]
    simp only [inner,Equiv.refl_apply,e,←sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul]
  rw [h,mul_pow,mul_pow,sq c⁻¹,sq d⁻¹,←mul_inv,←mul_inv,hc,hd]
  have ht : (#{s : Finset (Fin n) | q < #s}:ℝ) + #T = 2^n := by
    exact_mod_cast (show #{s : Finset (Fin n) | q < #s} + #T = 2^n by
      simpa [T,Fintype.card_finset] using card_filter_add_card_filter_not
        (s:=univ) (fun i : Finset (Fin n) => q < #i))
  unfold tail
  field_simp
  linarith

end ParityComposition.Readout
