module

public import Proofs.BarrierStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Selection with an upper spectral bound for an equal-norm tight frame. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Barrier
open Finset
open scoped Classical
variable {W I : Type} [Fintype W] [Fintype I] [Nonempty I] {G H : Op W}
  {u : I → Vec W} {S : Finset I} {b δ M a : ℝ} {k : ℕ}

omit [Fintype I] [Nonempty I] in
theorem advance (h : Inverse (gap u S b) G) (hd : 0 < δ) :
    ∃ H,Inverse (gap u S (b+δ)) H ∧ δ * size H ≤ tr G - tr H := by
  have eq : gap u S (b+δ) - δ • LinearMap.id = gap u S b := by
    rw [gap,gap,add_smul];abel
  have hp : strictPos (gap u S (b+δ)) := by
    intro v hv
    have hh := h.pos _ hv
    rw [←eq,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      sub_left,scale_left] at hh
    linarith [mul_nonneg hd.le (pos v)]
  obtain ⟨H,hH⟩ := inverse (gap_adj _ _ _) hp
  exact ⟨H,hH,hH.slope (by rw [eq];exact h)⟩

theorem steps [Nonempty W] (h : Tight u) (ha : 0 < a) (hd : 0 < δ)
    (hm : (Fintype.card W:ℝ) = M*a) (hs : 1 < δ*((Fintype.card I:ℝ)-M))
    (hk : k ≤ Fintype.card I) (hb : a+k*δ ≤ 1) :
    ∃ S : Finset I,#S = k ∧ ∃ G,Inverse (gap u S (a+k*δ)) G ∧ tr G ≤ M := by
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left (hm ▸ Nat.cast_nonneg _) ha
  have hc : 1 < δ * Fintype.card I := by linarith [mul_nonneg hd.le hM]
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    refine ⟨∅,card_empty,a⁻¹ • LinearMap.id,⟨gap_adj _ _ _,?_,?_⟩,?_⟩
    · intro v hv
      have hh : 0 < inner v v := lt_of_le_of_ne (pos _) (fun e => hv (definite e.symm))
      simpa [gap] using mul_pos ha hh
    · intro v;simp [gap,smul_smul,ha.ne']
    simp [tr,basis]
    rw [hm];field_simp;exact le_rfl
  | succ k ih =>
    push_cast at hb
    obtain ⟨S,he,G,hG,ht⟩ := ih (by omega) (by linarith)
    obtain ⟨H,hH,hh⟩ := advance hG hd
    have hp := mul_pos hd hH.size_pos
    have hu : tr H ≤ M := by linarith
    have hl : (#S:ℝ)/Fintype.card I ≤ k*δ := by
      rw [he,div_le_iff₀ hn,mul_assoc]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hc.le
    have hz : (#S:ℝ)/Fintype.card I < a+k*δ+δ := by linarith
    have hi : (#S:ℝ) < Fintype.card I := by exact_mod_cast (show #S < Fintype.card I by omega)
    have hsl := scalar_step hn hi hM hm hu (show a+k*δ+δ ≤ 1 by linarith) (by linarith) hd hs
    obtain ⟨i,hi,L,hL,hl⟩ := select_row (M:=M) h hH hz hd (by linarith) (by linarith) hsl
    push_cast;rw [show a+(k+1:ℝ)*δ = a+k*δ+δ by ring]
    exact ⟨Insert.insert i S,by rw [card_insert_of_notMem hi,he],L,hL,hl⟩

def restricted (u : I → Vec W) (S : Finset I) (b : ℝ) :=
  ∀ v,∑ i ∈ S,inner (u i) v ^ 2 ≤ b * inner v v

theorem Tight.select (h : Tight u) (ha : 0 < a) (hd : 0 < δ)
    (hs : 1 < δ*((Fintype.card I:ℝ)-Fintype.card W/a))
    (hk : k ≤ Fintype.card I) (hb : a+k*δ ≤ 1) :
    ∃ S : Finset I,#S = k ∧ restricted u S (a+k*δ) := by
  cases isEmpty_or_nonempty W
  · obtain ⟨S,_,he⟩ := exists_subset_card_eq (s:=univ) (by simpa using hk : k ≤ #(@univ I _))
    exact ⟨S,he,fun v => by simp [inner]⟩
  obtain ⟨S,he,G,hG,_⟩ := steps h ha hd (div_mul_cancel₀ _ ha.ne').symm hs hk hb
  refine ⟨S,he,fun v => ?_⟩
  have hv := hG.nn v
  simp only [gap,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.sum_apply,
    sub_left,scale_left,sum_left,beam_apply,←sq] at hv
  exact sub_nonneg.mp hv

end ParityComposition.Barrier
