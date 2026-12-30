module

public import Proofs.BlockCost
import Mathlib.Tactic.Linarith

/-! A single marked input at budget n−1. For two input bits the
affine and single-exception cases exhaust the truth tables. -/
@[expose] public section
noncomputable section
namespace ParityComposition.OneMissing
open Finset Code
open scoped Classical symmDiff

variable {A : Type} [Fintype A] {q : ℕ}

theorem point (y : Cube A) [Nonempty A] :
    error (fun x => decide (x = y)) (Fintype.card A-1) =
      1/(1+((2:ℝ)^Fintype.card A-1)^2) := by
  let D : Finset (Finset A) := univ
  have hd : 1 < #D := by
    rw [show D = univ by rfl,card_univ,Fintype.card_finset]
    exact one_lt_pow₀ (by decide) Fintype.card_pos.ne'
  have hm : missing D (Fintype.card A-1) = 1 := by
    obtain ⟨s,e⟩ := missing_attained D (Fintype.card A-1)
    rw [← e,card_eq_one]
    refine ⟨s ∆ univ,?_⟩
    ext t
    simp only [mem_filter,D,mem_univ,true_and,mem_singleton]
    have h₀ := Fintype.card_pos (α:=A)
    constructor
    · intro h
      have hh := card_le_univ (t ∆ s)
      have eq : t ∆ s = univ := eq_univ_of_card _ (by omega)
      rw [← eq,symmDiff_comm t s,cancel]
    rintro rfl
    rw [symmDiff_comm (s ∆ univ),cancel,card_univ]
    omega
  have e : (fun x => decide (x = y)) = test D ∘ translate y := by
    funext x
    simp only [test,Function.comp_apply,decide_eq_decide]
    constructor
    · rintro rfl s _
      simp [mask,translate]
    intro h
    funext i
    have hh := h {i} (mem_univ _)
    cases hx : x i <;>cases hy : y i <;>try rfl
    all_goals norm_num [mask,translate,hx,hy] at hh
  rw [e,(shift_cost (test D) y).2.2.2 _ |>.2.1]
  have hl : lin D := ⟨mem_univ _,fun _ _ _ _ => mem_univ _⟩
  simpa [D,Fintype.card_finset] using (singleton_missing hl hd hm).2.1

theorem flip_output (f : Cube A → Bool) (b : Bool) (q : ℕ) :
    error (fun x => Bool.xor b (f x)) q = error f q := by
  have e (g : Cube A → Bool) (ε : ℝ) (h : decision g ε q) :
      decision (fun x => Bool.xor b (g x)) ε q := by
    obtain ⟨W,_,U,a,c,hU,ha,hc,he⟩ := decision_iff.mp h
    refine decision_iff.mpr ⟨W,inferInstance,U,a,sign b • c,hU,ha,by simp [hc],fun x => ?_⟩
    rw [sign_xor,scale_left,mul_mul_mul_comm,sign_mul,one_mul];exact he x
  unfold error
  congr 1
  ext ε
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun _ => ⟨fun h => by simpa using e _ _ h,e f ε⟩

def table (a b c d : Bool) (x y : Bool) :=
  if x then (if y then d else c) else (if y then b else a)

theorem classify : ∀ a b c d : Bool,∃ z : Bool,
    (∃ i j : Bool,∀ x y : Bool,table a b c d x y =
      Bool.xor z (Bool.xor (i && x) (j && y))) ∨
    (∃ i j : Bool,∀ x y : Bool,table a b c d x y =
      Bool.xor z (decide (x=i ∧ y=j))) := by decide +kernel

theorem two (f : Cube Bool → Bool) : error f 1 ≤ 1/10 := by
  let t (i j k : Bool) := if k then i else j
  have de (x : Cube Bool) : x = t (x true) (x false) := by ext i;cases i <;>rfl
  have eq (x : Cube Bool) : f x = table (f (t false false)) (f (t false true))
      (f (t true false)) (f (t true true)) (x true) (x false) := by
    conv_lhs => rw [de x]
    cases x true <;>cases x false <;>rfl
  obtain ⟨z,⟨i,j,h⟩|⟨i,j,h⟩⟩ := classify (f (t false false)) (f (t false true))
    (f (t true false)) (f (t true true))
  · let τ (x : Cube Bool) := t (i && x true) (j && x false)
    have e : f = fun x => Bool.xor z (parity Bool (τ x)) := by
      funext x
      rw [eq,h]
      congr 1
      apply Substitution.sign_inj
      simp [sign_xor,parity_sign,τ,t]
    have pr : projects (parity Bool) (fun x => parity Bool (τ x)) := by
      refine ⟨fun b => if t i j b then some b else none,fun _ => false,
        fun x => congrArg (parity _) (funext fun b => ?_)⟩
      cases b <;>cases i <;>cases j <;>simp [τ,t]
    have hc := pr.cost (le_refl 0)
    rw [parity_cost _ le_rfl (by norm_num),Fintype.card_bool] at hc
    rw [e,flip_output]
    have hd := decision_iff.mpr ((ampl_iff le_rfl).mpr (show L (fun x => parity Bool (τ x)) 0 ≤
      2*1 from hc))
    have hu : error (fun x => parity Bool (τ x)) 1 ≤ 0 := csInf_le ⟨0,fun _ h => h.1⟩ ⟨le_rfl,hd⟩
    exact hu.trans (by norm_num)
  have e : f = fun x => Bool.xor z (decide (x=t i j)) := by
    funext x
    rw [eq,h]
    congr 1
    rw [decide_eq_decide]
    exact ⟨fun ⟨u,v⟩ => by rw [de x,u,v],fun e => by rw [e];exact ⟨rfl,rfl⟩⟩
  rw [e,flip_output]
  have a := point (t i j)
  norm_num at a
  exact a.le

theorem two_norm :
    IsGreatest {r : ℝ | ∃ p : Vec (Cube Bool),(∀ x,|p x| ≤ 1) ∧ fcbNorm p 2 = r}
      (5/4) := by
  obtain ⟨E,⟨⟨f,hf⟩,he⟩,_,_,hm⟩ := maximal_norm Bool 1 (by simp)
  have hl := he (show error (fun x : Cube Bool => decide (x = fun _ => false)) 1 ∈
    Set.range (fun g : Cube Bool → Bool => error g 1) from ⟨_,rfl⟩)
  have hp := point (fun _ : Bool => false)
  norm_num at hp
  rw [hp] at hl
  have eq := le_antisymm (hf ▸ two f : E ≤ 1/10) hl
  rw [eq] at hm
  norm_num at hm
  exact hm

end ParityComposition.OneMissing
