module

public import Proofs.Lifts

@[expose] public noncomputable section

namespace ProfiniteFibres.Euler
open Classical

def affineFun (a b : ℚ) (x : Line) := atPt (ofLex x).1
  (WithBot.map (fun t => a*t+b) (ofLex x).2)

def affine (a b : ℚ) (h : 0 < a) : Lift := make (affineFun a b) (by
    intro x y he
    rcases Prod.Lex.lt_iff.mp he with hn|⟨he,hx⟩
    · exact rise hn
    unfold affineFun
    rw [he]
    apply within
    generalize (ofLex x).2 = u at *
    generalize (ofLex y).2 = v at *
    induction u using WithBot.recBotCoe with
    | bot =>
      induction v using WithBot.recBotCoe with
      | bot => exact (lt_irrefl _ hx).elim
      | coe => exact WithBot.bot_lt_coe _
    | coe u =>
      induction v using WithBot.recBotCoe with
      | bot => exact (not_lt_of_ge bot_le hx).elim
      | coe v =>
        exact WithBot.coe_lt_coe.mpr (add_lt_add_left (mul_lt_mul_of_pos_left
          (WithBot.coe_lt_coe.mp hx) h) _))
  (by
    apply points
    intro n x
    induction x using WithBot.recBotCoe with
    | bot => exact ⟨atPt n ⊥,rfl⟩
    | coe x =>
      refine ⟨atPt n ↑((x-b)/a),?_⟩
      change atPt n ↑(a*((x-b)/a)+b) = _
      rw [mul_div_cancel₀ _ h.ne',sub_add_cancel])
  (fun _ _ => rfl)

def T := affine 1 1 one_pos
def R := affine 1 (-1) one_pos
def D := affine 2 0 (by decide)

lemma T_bot (n : ℤ) : run T (atPt n ⊥) = atPt n ⊥ := rfl
lemma R_bot (n : ℤ) : run R (atPt n ⊥) = atPt n ⊥ := rfl
lemma D_bot (n : ℤ) : run D (atPt n ⊥) = atPt n ⊥ := rfl
lemma T_coe (n : ℤ) (x : ℚ) : run T (atPt n ↑x) = atPt n ↑(x+1) := by
  change atPt n ↑((1:ℚ)*x+1) = _; rw [one_mul]
lemma R_coe (n : ℤ) (x : ℚ) : run R (atPt n ↑x) = atPt n ↑(x-1) := by
  change atPt n ↑((1:ℚ)*x+ -1) = _; rw [one_mul,sub_eq_add_neg]
lemma D_coe (n : ℤ) (x : ℚ) : run D (atPt n ↑x) = atPt n ↑(2*x) := by
  change atPt n ↑((2:ℚ)*x+0) = _; rw [add_zero]

lemma inverse_T : T⁻¹ = R := by
  apply inv_eq_of_mul_eq_one_right
  apply run_ext
  intro n x
  induction x using WithBot.recBotCoe with
  | bot => rfl
  | coe x => rw [run_mul,R_coe,T_coe,sub_add_cancel,run_one]

lemma transvection : D*T*D⁻¹*T⁻¹ = T := by
  rw [mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply run_ext
  intro n x
  induction x using WithBot.recBotCoe with
  | bot => rfl
  | coe x =>
    simp only [run_mul,T_coe,D_coe]
    rw [show (2:ℚ)*(x+1) = 2*x + 1 + 1 from by ring]

end ProfiniteFibres.Euler
