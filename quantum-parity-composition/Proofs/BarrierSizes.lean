module

public import Proofs.BarrierSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two useful parameter choices for the frame selection lemma. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Barrier
open Finset
open scoped Classical
variable {W I : Type} [Fintype W] [Fintype I] [Nonempty I]
  {u : I → Vec W} {S : Finset I} {b c γ η : ℝ} {k : ℕ}

omit [Fintype I] [Nonempty I] in
theorem restricted.mono (h : restricted u S b) (he : b ≤ c) : restricted u S c :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right he (pos v))

omit [Fintype I] [Nonempty I] in
theorem restricted.dual (h : restricted u S b) (hb : 0 ≤ b) (v : Vec I) :
    let w := ∑ i ∈ S,v i • u i
    inner w w ≤ b * ∑ i ∈ S,v i ^ 2 := by
  let w := ∑ i ∈ S,v i • u i
  have he : inner w w = ∑ i ∈ S,v i * inner (u i) w := by
    conv_lhs => lhs;unfold w
    simp only [sum_left,scale_left]
  rcases (pos w).eq_or_lt with hz|hz
  · change inner w w ≤ _
    rw [←hz];positivity
  have hh := sum_mul_sq_le_sq_mul_sq S v (fun i => inner (u i) w)
  rw [←he] at hh
  apply le_of_mul_le_mul_right _ hz
  have hv := hh.trans (mul_le_mul_of_nonneg_left (h w) (sum_nonneg fun _ _ => sq_nonneg _))
  change inner w w * _ ≤ _
  linarith

theorem Tight.half (h : Tight u) (hn : Fintype.card I = 2*k)
    (he : 0 < η) (he' : η ≤ 1/4)
    (hw : (Fintype.card W:ℝ) ≤ η^2/2 * Fintype.card I) :
    ∃ S : Finset I,#S = k ∧ restricted u S (1/2+2*η) := by
  let n : ℝ := Fintype.card I
  have hN : 0 < n := by unfold n;positivity
  have hs : 1 < (1+η)/n * (n-Fintype.card W/η) := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hN]
    have h₁ : (Fintype.card W:ℝ)/η ≤ η/2*n := by
      rw [div_le_iff₀ he];unfold n;linarith
    have h₂ : η*(η*n) ≤ (1/4)*(η*n) := mul_le_mul_of_nonneg_right he' (by positivity)
    linarith [mul_le_mul_of_nonneg_left h₁ he.le,mul_pos he hN]
  have hb : η+k*((1+η)/n) ≤ 1/2+2*η := by
    have hk : n = 2*(k:ℝ) := by unfold n;exact_mod_cast hn
    rw [←mul_div_assoc]
    have e : (k:ℝ)*(1+η)/n = (1+η)/2 := by
      rw [div_eq_div_iff hN.ne' (by norm_num),hk];ring
    linarith
  obtain ⟨S,hS,hu⟩ := h.select he (by positivity : 0 < (1+η)/n)
    hs (show k ≤ Fintype.card I by omega) (by linarith)
  exact ⟨S,hS,hu.mono hb⟩

theorem Tight.small (h : Tight u) (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (hw : (Fintype.card W:ℝ) = (1-2*γ) * Fintype.card I) :
    ∃ S : Finset I,γ^2/8 * Fintype.card I ≤ (#S:ℝ) ∧ restricted u S (1-γ/2) := by
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by unfold n;positivity
  have ha : 0 < 1-γ := by linarith
  have hs : 1 < 2/(γ*n)*(n-Fintype.card W/(1-γ)) := by
    change (Fintype.card W:ℝ) = (1-2*γ)*n at hw
    rw [hw]
    field_simp
    nlinarith
  let k := ⌊γ^2/4*n⌋₊
  have hk : (k:ℝ) ≤ γ^2/4*n := Nat.floor_le (by positivity)
  have he : (k:ℝ) ≤ n := hk.trans (mul_le_of_le_one_left hn.le (by nlinarith))
  have hb : 1-γ+k*(2/(γ*n)) ≤ 1-γ/2 := by
    rw [←mul_div_assoc,←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨S,hh,hu⟩ := h.select ha (by positivity : 0 < 2/(γ*n))
    hs (show k ≤ Fintype.card I from Nat.cast_le.mp he) (by linarith)
  have hf : γ^2/4*n < (k:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases h₀ : k=0
  · let i := Classical.arbitrary I
    refine ⟨{i},?_,fun v => ?_⟩
    · rw [card_singleton,Nat.cast_one]
      rw [h₀,Nat.cast_zero] at hf
      unfold n at hf;linarith
    rw [sum_singleton]
    have e : inner (u i) (u i) = 1-2*γ := by
      apply mul_left_cancel₀ hn.ne'
      rw [mul_comm n (1-2*γ)]
      exact (h.equal i).trans hw
    have hcs := sum_mul_sq_le_sq_mul_sq univ (u i) v
    simp only [sq] at hcs
    rw [sq]
    exact hcs.trans (mul_le_mul_of_nonneg_right (e.trans_le (by linarith)) (pos v))
  refine ⟨S,?_,hu.mono hb⟩
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  rw [hh];unfold n at hf;linarith

end ParityComposition.Barrier
