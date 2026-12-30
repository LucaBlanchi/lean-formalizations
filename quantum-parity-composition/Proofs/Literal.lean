module

public import Proofs.Projections
public import Proofs.ExactProducts
public import Proofs.Parallel

/-! Only literals give a universal multiplicative law for decision
or phase-amplitude complexity. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Substitution
open Finset
open scoped Classical
variable {B : Type} [Fintype B] {g : Cube B → Bool} {c : ℕ}

omit [Fintype B] in
theorem degree_zero {u : Vec (Cube B)} (hu : u ∈ low _ 1) (x y : Cube B) : u x = u y := by
  induction hu using Submodule.span_induction with
  | zero => rfl
  | add v w _ _ a b => simp [a,b]
  | smul a v _ h => simp [h]
  | mem u hu =>
    obtain ⟨n,hn,a,rfl⟩ := hu
    have e : n = 0 := by omega
    subst n
    simp [character]

theorem one_phase (h : L₀ g = 1) : literal g := by
  obtain ⟨i,hi⟩ := last_coordinate (q:=0) h
  let y : Cube B := fun _ => false
  refine ⟨i,g y,fun x => sign_inj ?_⟩
  have hh := degree_zero hi x y
  change sign (x i)*sign (g x) = sign false*sign (g y) at hh
  rw [sign_false,one_mul] at hh
  rw [sign_xor,← hh,mul_comm (sign (x i)),mul_assoc,sign_mul,mul_one]

theorem universal_decision (h : ∃ x y,g x ≠ g y) :
    (∀ (A : Type) [Fintype A] (f : Cube A → Bool) (ε : ℝ),0 ≤ ε → ε < 1/2 →
      Q (blockCompose f g) ε = c*Q f ε) ↔ c = 1 ∧ literal g := by
  constructor
  · intro law
    obtain ⟨ε,p,k,e⟩ := td_attained g
    have a := law Unit (parity Unit) ε p k
    rw [Q_half _ p,Q_half _ p,one_block g p,parity_cost Unit p k,e,Fintype.card_unit] at a
    have b := law Bool (parity Bool) 0 le_rfl (by norm_num)
    rw [Q_half _ le_rfl,Q_half _ le_rfl,parity_cost Bool le_rfl (by norm_num),
      Fintype.card_bool,L_zero] at b
    have lo := (xor_bounds g g le_rfl (by norm_num)).1
    rw [L_zero,L_zero] at lo
    have hi := two_blocks g
    have d := td_lower g le_rfl (by norm_num)
    rw [L_zero] at d
    have pos := cost_pos h
    norm_num at a b
    exact ⟨by omega,one_phase (by omega)⟩
  rintro ⟨rfl,hg⟩ A _ f ε p _
  rw [one_mul]
  exact (literal_costs f hg p).2

theorem universal_amplitude (h : ∃ x y,g x ≠ g y) :
    (∀ (A : Type) [Fintype A] (f : Cube A → Bool) (ε : ℝ),0 ≤ ε → ε < 1/2 →
      L (blockCompose f g) ε = c*L f ε) ↔ c = 1 ∧ literal g := by
  constructor
  · intro law
    have a := law Unit (parity Unit) 0 le_rfl (by norm_num)
    rw [one_block g le_rfl,parity_cost Unit le_rfl (by norm_num),L_zero,Fintype.card_unit,mul_one] at a
    have b := law Bool (conjunction Bool) 0 le_rfl (by norm_num)
    rw [L_zero,L_zero,and_cost,Fintype.card_bool] at b
    have hd := pair_decide (conjunction Bool) ((decision_at (le_refl 0)).mpr (le_refl (Q g 0)))
    rw [decision_iff,ampl_iff le_rfl,L_zero,Q_half _ le_rfl,L_zero,b] at hd
    have pos := cost_pos h
    exact ⟨by omega,one_phase (by omega)⟩
  rintro ⟨rfl,hg⟩ A _ f ε p _
  rw [one_mul]
  exact (literal_costs f hg p).1

end ParityComposition.Substitution
