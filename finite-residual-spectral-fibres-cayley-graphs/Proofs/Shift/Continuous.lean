module
public import Proofs.Shift.Ordered

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

open Topology
variable (u : Bits) (n : ℕ)

lemma nearby (r : P → Bool) (v : Plane) :
    ∀ᶠ s in 𝓝 r, paint u s v = paint u r v := by
  have H : ∀ᶠ s in 𝓝 r, signalAt s (primitive v) ↔ signalAt r (primitive v) := by
    by_cases h : hit (primitive v) base
    · obtain ⟨x,hx⟩ := h
      have hh (t) : signalAt t (primitive v) ↔ t x = true := by
        refine ⟨?_,fun a => ⟨x,hx,a⟩⟩
        rintro ⟨y,hy,he⟩
        have e : Same (act x base) (act y base) := by
          unfold Same at *
          rcases hx with a|a <;> rcases hy with b|b <;> rw [a] at b <;> simp_all [neg_eq_iff_eq_neg]
        rwa [base_line e]
      have he : ∀ᶠ s in 𝓝 r, s x = r x :=
        (show ContinuousAt (fun s : P → Bool => s x) r from (continuous_apply x).continuousAt).eventually
          (show ∀ᶠ b in 𝓝 (r x), b = r x from by simp [nhds_discrete])
      filter_upwards [he] with s hs
      rw [hh,hh,hs]
    have hn (t) : ¬ signalAt t (primitive v) := fun ⟨x,a,_⟩ => h ⟨x,a⟩
    exact Eventually.of_forall fun s => iff_of_false (hn s) (hn r)
  filter_upwards [H] with s hs
  have hl : lit u s v ↔ lit u r v := by unfold lit;rw [hs]
  unfold paint
  split_ifs <;> first | rfl | tauto

open Classical in
def code (r : P → Bool) (w : P) := decide (w ∈ K (paint u r) n)

lemma read_code (r : P → Bool) (w : P) :
    code u n r w = true ↔ w ∈ K (paint u r) n := by simp [code]

lemma continuous_code : Continuous (code u n) := by
  apply continuous_pi
  intro w
  apply continuous_iff_continuousAt.mpr
  intro r
  apply tendsto_nhds_of_eventually_eq
  have e : ∀ᶠ s in 𝓝 r, ∀ v ∈ (skew w).support, paint u s v = paint u r v :=
    (Finset.eventually_all _).mpr (fun v _ => nearby u r v)
  filter_upwards [e] with s hs
  have he : count (paint u s) w = count (paint u r) w := by
    rw [count,count,weigh,weigh,Finsupp.liftAddHom_apply,Finsupp.liftAddHom_apply]
    apply Finsupp.sum_congr
    intro v hv
    rw [hs v hv]
  apply Bool.eq_iff_iff.mpr
  rw [read_code,read_code]
  change (_ ∧ (count (paint u s) w : ZMod n) = 0) ↔ _ ∧ (count (paint u r) w : ZMod n) = 0
  rw [he]

lemma injective_code (hn : 2 ∣ n) : Injective (code u n) := by
  have h (r : P → Bool) (x : P) :
      r x = true ↔ code u n r (test (pick ((4 : ℕ) • act x base))) ≠ true := by
    rw [← at_orbit u r x,reduced,ne_eq,read_code]
    change _ ↔ ¬ (test _ ∈ D₂ ∧ (count (paint u r) (test _) : ZMod n) = 0)
    rw [and_iff_right (test_mem _),count_test]
    rw [picked]
    generalize (4 : ℕ) • act x base = v
    by_cases hl : lit u r v
    · have h1 : (1 : ZMod n) ≠ 0 := by
        intro he
        have := congrArg (ZMod.castHom hn (ZMod 2)) he
        rw [map_one,map_zero] at this
        exact one_ne_zero this
      rcases active u r v hl with e|e <;> simp [e,h1,hl]
    simp [hl,dark u r v hl]
  intro r s e
  funext x
  exact Bool.eq_iff_iff.mpr (by rw [h r,h s,e])

end FiniteResidual.Shift
