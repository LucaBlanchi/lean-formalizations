module

public import Proofs.Element
import Mathlib.Tactic.Linarith

/-! Identification of the even-level norm maximum. The worst function
provides a maximizing sign. The reverse bound uses the sign of a test
measure and passes to the infimum of achievable errors. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical
variable {A : Type} [Fintype A] {q : ℕ}

def fcbNorm (p : Vec (Cube A)) (t : ℕ) := sInf {r : ℝ | FourierBound p t r}

theorem cube_low (p : Vec (Cube A)) : p ∈ low A (Fintype.card A+1) := by
  rw [Probe.fourier_expansion p]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (low_mono (Nat.succ_le_succ (card_le_univ i))
      (low_prod i (fun j (x : Cube A) => sign (x j)) (fun j => low_bit _))))

theorem error_strict (f : Cube A → Bool) (hq : Fintype.card A ≤ 2*q) :
    0 ≤ error f q ∧ error f q < 1/2 := by
  obtain ⟨ε,hε,he,ha⟩ := strict_ampl f (cube_low (fun x => sign (f x))) (fun x => by simp)
  have e : ε ∈ {r : ℝ | 0 ≤ r ∧ decision f r q} :=
    ⟨hε,decision_iff.mpr (ha.mono hq le_rfl)⟩
  exact ⟨le_csInf ⟨ε,e⟩ (fun _ h => h.1),(csInf_le ⟨0,fun _ h => h.1⟩ e).trans_lt he⟩

namespace Probe

theorem max_upper {E : ℝ} (hE : ∀ f : Cube A → Bool,error f q ≤ E) (he : E < 1/2)
    {p : Vec (Cube A)} (hp : ∀ x,|p x| ≤ 1) : FourierBound p (2*q) (1/(1-2*E)) := by
  apply (duality _ _).mpr
  intro H _ u v D μ hc huv hv ht
  let f (x) := decide (μ x < 0)
  have hsign (x) : μ x * sign (f x) = |μ x| := by
    by_cases h : μ x < 0
    · simp [f,h,abs_of_neg h]
    simp [f,h,abs_of_nonneg (le_of_not_gt h)]
  let M := ∑ x,|μ x|
  have ub (ε : ℝ) (h : decision f ε q) : (1-2*ε)*M ≤ inner v v := by
    obtain ⟨W,_,U,a,b,hU,ha,hb,hf⟩ := decision_iff.mp h
    let r (x) := inner b (U x a)
    have el : element r (2*q) := ⟨W,inferInstance,U,a,b,hU,ha,hb,fun _ => rfl⟩
    have e := (duality _ _).mp ((unit_ball _ _).mpr el) H _ u v D μ hc huv hv ht
    rw [one_mul] at e
    unfold M
    rw [mul_sum]
    refine le_trans ?_ ((le_abs_self _).trans e)
    refine sum_le_sum fun x _ => ?_
    have a₁ := mul_le_mul_of_nonneg_left (hf x) (abs_nonneg (μ x))
    rw [← hsign x,mul_assoc,mul_assoc,← mul_assoc (sign _),sign_mul,one_mul] at a₁
    rw [mul_comm,← hsign,mul_assoc]
    exact a₁
  have hh : (1-2*E)*M ≤ inner v v := by
    by_cases h : 0 < M
    · have h₀ : (M-inner v v)/(2*M) ≤ error f q := by
        refine le_csInf ⟨1/2,by norm_num,decision_iff.mpr (fair le_rfl)⟩ ?_
        rintro ε ⟨_,hε⟩
        rw [div_le_iff₀ (by positivity)]
        linarith [ub ε hε]
      have h₁ := (div_le_iff₀ (by positivity : 0 < 2*M)).mp (h₀.trans (hE f))
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp h)).trans hv.le
  have le : |inner μ p| ≤ M := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun x _ => by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (hp x)
  apply le.trans
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by linarith),mul_comm]
  exact hh

theorem by_sign {f : Cube A → Bool} {r : ℝ} (h : FourierBound (fun x => sign (f x)) (2*q) r) :
    1 ≤ r ∧ decision f ((1-r⁻¹)/2) q := by
  have hb := (duality _ _).mp h
  have h₁ : 1 ≤ r := by simpa using scalar hb (fun _ => false)
  have hr : 0 < r := by linarith
  have e : element (r⁻¹ • (fun x => sign (f x))) (2*q) := by
    apply (unit_ball _ _).mp
    apply (duality _ _).mpr
    intro H _ u v D μ hc huv hv ht
    rw [scale_right,abs_mul,abs_of_pos (inv_pos.mpr hr),one_mul]
    exact (mul_le_mul_of_nonneg_left (hb H _ u v D μ hc huv hv ht) (inv_pos.mpr hr).le).trans_eq
      (inv_mul_cancel_left₀ hr.ne' _)
  obtain ⟨W,_,U,a,b,hU,ha,hb',e⟩ := e
  refine ⟨h₁,decision_iff.mpr ⟨W,inferInstance,U,a,b,hU,ha,hb',fun x => ?_⟩⟩
  rw [e,Pi.smul_apply,smul_eq_mul,mul_left_comm,sign_mul]
  linarith

end Probe

theorem maximal_norm (A : Type) [Fintype A] (q : ℕ) (hq : Fintype.card A ≤ 2*q) :
    ∃ E : ℝ,IsGreatest (Set.range (fun f : Cube A → Bool => error f q)) E ∧
      0 ≤ E ∧ E < 1/2 ∧
      IsGreatest {r : ℝ | ∃ p : Vec (Cube A),(∀ x,|p x| ≤ 1) ∧ fcbNorm p (2*q) = r}
        (1/(1-2*E)) := by
  obtain ⟨f,_,hi⟩ := exists_max_image univ (fun f : Cube A → Bool => error f q) univ_nonempty
  have he := error_strict f hq
  have ub := @Probe.max_upper A _ q (error f q) (fun g => hi g (mem_univ _)) he.2
  have le (p : Vec (Cube A)) (hp : ∀ x,|p x| ≤ 1) : fcbNorm p (2*q) ≤ 1/(1-2*error f q) := by
    refine csInf_le ⟨0,fun r h => ?_⟩ (ub hp)
    exact (abs_nonneg _).trans (Probe.scalar ((Probe.duality _ _).mp h) (fun _ => false))
  refine ⟨error f q,⟨⟨f,rfl⟩,?_⟩,he.1,he.2,⟨⟨fun x => sign (f x),by simp,?_⟩,?_⟩⟩
  · rintro _ ⟨g,rfl⟩;exact hi g (mem_univ _)
  · apply le_antisymm (le _ (by simp))
    refine le_csInf ⟨_,ub (p:=fun x => sign (f x)) (by simp)⟩ ?_
    intro r h
    obtain ⟨h₁,hd⟩ := Probe.by_sign h
    have hr : 0 < r := by linarith
    have hε : 0 ≤ (1-r⁻¹)/2 := by linarith [inv_le_one_of_one_le₀ h₁]
    have b : error f q ≤ (1-r⁻¹)/2 := csInf_le ⟨0,fun _ h => h.1⟩ ⟨hε,hd⟩
    have c : 1/r ≤ 1-2*error f q := by rw [one_div];linarith
    rwa [div_le_iff₀ hr,mul_comm,← div_le_iff₀ (by linarith [he.2] : 0 < 1-2*error f q)] at c
  rintro _ ⟨p,hp,rfl⟩;exact le p hp

end ParityComposition
