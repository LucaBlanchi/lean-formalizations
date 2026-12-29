module
public import Proofs.Twist
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)
namespace G
variable {D} {d e : K}

variable (F : D.G d ≃* D.G e)

theorem left_unit (a : W p K) (h : red p a ≠ 0) : Function.Injective (a * ·) := by
  intro x y he
  dsimp only at he
  have hh : a * (x-y) = 0 := by rw [mul_sub,he,sub_self]
  have hr := congrArg (red p) hh
  rw [map_mul,map_zero] at hr
  obtain ⟨z,hz⟩ := ker_red ((mul_eq_zero.mp hr).resolve_left h)
  rw [hz,mul_inc] at hh
  have h0 := inc_inj (hh.trans (map_zero _).symm)
  exact sub_eq_zero.mp (hz.trans (by rw [(mul_eq_zero.mp h0).resolve_left h,map_zero]))

theorem fractional :
    ∃ (a b c r : ℕ) (Q : W p K), (a : K) + b*D.α ≠ 0 ∧
      ((a : W p K)+b*D.u e)*Q = (c : W p K)+r*D.u e ∧
      ∀ v, induced F (D.u d • v) = Q • induced F v := by
  obtain ⟨a,b,c,r,h,H⟩ := pencil F.symm
  let A : W p K := (a : W p K)+b*D.u e
  have hinj := left_unit A (by simpa [A] using h)
  obtain ⟨Q,hQ⟩ := (Finite.surjective_of_injective hinj) (c+r*D.u e)
  dsimp only at hQ
  refine ⟨a,b,c,r,Q,h,hQ,fun v => ?_⟩
  have h' : A • induced F (D.u d • v) = A • (Q • induced F v) := by
    rw [← mul_smul,hQ]
    exact H v
  exact Prod.ext (hinj (congrArg Prod.fst h')) (hinj (congrArg Prod.snd h'))

theorem galois :
    ∃ (σ : K ≃ₐ[ZMod p] K) (a b c r : ℕ),
      (∀ x, Inter F x (σ x)) ∧ (a : K) + b*D.α ≠ 0 ∧
      ((a : K)+b*D.α) * σ D.α = c+r*D.α := by
  obtain ⟨a,b,c,r,Q,h,hQ,he⟩ := fractional F
  have H : Inter F D.α (red p Q) := by
    intro v
    rw [← D.red_u d,inc_red,inc_red,smul_assoc,smul_assoc,map_nsmul,he]
  obtain ⟨σ,hσ,hα⟩ := σ_exists F H
  refine ⟨σ,a,b,c,r,hσ,h,?_⟩
  rw [hα]
  simpa using congrArg (red p) hQ

theorem scalar_lift (hi : ∀ x, Inter F x x) :
    ∃ a b c r : ℕ, (a : K) + b*D.α ≠ 0 ∧
      ((a : W p K)+b*D.u e)*D.u d = (c : W p K)+r*D.u e := by
  obtain ⟨a,b,c,r,Q,h,hQ,he⟩ := fractional F
  have ha : red p Q = D.α := by
    apply Inter.unique F _ (hi _)
    intro v
    rw [← D.red_u d,inc_red,inc_red,smul_assoc,smul_assoc,map_nsmul,he]
  obtain ⟨w,hw⟩ := ker_red (a := Q-up p D.α) (by simp [ha])
  have heq : Q = D.u w := sub_eq_iff_eq_add'.mp hw
  have H (v : V p K) (n : ℕ) : induced F (D.u d ^ n • v) = Q ^ n • induced F v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',mul_smul,mul_smul,he,ih]
  obtain ⟨v,hv⟩ := ind_surj F (1,0)
  have hc := H v (Fintype.card K)
  rw [heq,u_card,u_card] at hc
  have ht := he v
  rw [u,add_smul,map_add,hc,hi d,← add_smul,hv] at ht
  have hh : D.u d = Q := by simpa [u] using congrArg Prod.fst ht
  exact ⟨a,b,c,r,h,by rw [hh]; exact hQ⟩
