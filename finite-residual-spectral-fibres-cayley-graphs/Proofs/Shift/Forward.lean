module
public import Proofs.Shift.Nielsen

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

variable {r s : P → Bool} {x : P} (u : Bits)

lemma carries (T : MulAut P) (w : P) : T w ∈ D₂ ↔ w ∈ D₂ := by
  have he : D₂.map T.toMonoidHom = D₂ := map_derivedSeries_eq T.surjective 2
  conv => lhs;rw [← he,Subgroup.mem_map_equiv, T.symm_apply_apply]

lemma invariant (h : Move r s x) (T : MulAut P) (ha : T a = a)
    (ht : ∀ w, index (T w) = act x (index w)) {w : P} (hw : w ∈ D₂) :
    count (paint u s) (T w) = count (paint u r) w := by
  rw [gen_two] at hw
  induction hw using Subgroup.closure_induction with
  | one => rw [map_one,count_one,count_one]
  | mem w hw =>
    obtain ⟨z,_,⟨t,rfl⟩,rfl⟩ := hw
    have hc : T (cj z (test t)) = cj (T z) (test (T t)) := by
      simp only [cj,test,map_mul,map_inv,map_commutatorElement,ha]
    rw [hc,count_cj _ (test_mem _),count_cj _ (test_mem _),count_test,count_test,ht,sign,sign,
      ← map_neg,paint_act h,paint_act h]
  | mul v w hv hw ih ik =>
    change v ∈ generated (Set.range test) at hv
    change w ∈ generated (Set.range test) at hw
    rw [← gen_two] at hv hw
    rw [map_mul,count_mul _ ((carries _ _).mpr hv) ((carries _ _).mpr hw),
      count_mul _ hv hw,ih,ik]
  | inv v hv ih =>
    change v ∈ generated (Set.range test) at hv
    rw [← gen_two] at hv
    rw [map_inv,count_inv _ ((carries _ _).mpr hv),count_inv _ hv,ih]

theorem forward (n : ℕ) (h : Move r s x) :
    Nonempty (J (paint u r) n ≃* J (paint u s) n) := by
  obtain ⟨T,ha,ht⟩ := nielsen x
  refine ⟨QuotientGroup.congr _ _ T ?_⟩
  ext w
  change w ∈ (K (paint u r) n).map T.toMonoidHom ↔ _
  rw [Subgroup.mem_map_equiv]
  obtain ⟨v,rfl⟩ := T.surjective w
  rw [T.symm_apply_apply]
  change (v ∈ D₂ ∧ (count (paint u r) v : ZMod n) = 0) ↔
    T v ∈ D₂ ∧ (count (paint u s) (T v) : ZMod n) = 0
  rw [carries]
  exact and_congr_right (fun hv => by rw [invariant u h T ha ht hv])

theorem converse {n : ℕ} (hn : 2 ∣ n) (hu : Rich u)
    {H T : Type} [CommGroup H] [CommGroup T]
    (he : Related (J (paint u r) n × H) (J (paint u s) n × T)) :
    ∃ x, Move r s x := by
  obtain ⟨L,hL⟩ := compare hn hu (painted u r) (painted u s) he
  exact decode u r s L hL

end FiniteResidual.Shift
