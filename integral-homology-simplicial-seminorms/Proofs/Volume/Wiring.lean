module
public import Proofs.Volume.Compat
public import Proofs.Volume.Cost
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Diagonal Obstruction
abbrev Product := Multiple ℕ E

/-- Non-effective coding is used only to furnish an auxiliary representation
of the recursively presented group. -/
theorem wire (L : ℕ) :
    ∃ G : Type, ∃ _ : Group G, ∃ j : Product →* G, Nonempty (Bridge j) ∧
    ∃ r : K L →* G, ∀ i m, m < 5 → r (pin L m i) = j (inc i (label L i m)) := by
  let _ : Countable Product := countable_multiple _ _
  obtain ⟨g,hg⟩ := exists_surjective_nat Product
  let assignments (n : ℕ) : Product :=
    if n.unpair.2 < 5 then inc n.unpair.1 (label L n.unpair.1 n.unpair.2)
    else g n.unpair.1
  have ha : Surjective assignments := by
    intro x
    obtain ⟨n,rfl⟩ := hg x
    exact ⟨Nat.pair n 5,by simp [assignments]⟩
  obtain ⟨G,grp,p,_,j,_,hj,h⟩ := coded _ ha
  have e (i m : ℕ) (hm : m < 5) : p (FreeGroup.mk (slot m i)) = (j.comp (inc i)) (label L i m) := by
    rw [slot,cable_eval,h]
    simp [assignments,hm]
  exact ⟨G,grp,j,hj,projects p (fun i => j.comp (inc i)) e⟩

theorem samples : ∃ L : ℕ, ∀ i, ∃ s : Sample E (output i),
    s.a = peripheral L (output i) ∧ s.b = longitude := by
  obtain ⟨C,hC,h⟩ := int_bound
  obtain ⟨L,hL⟩ := exists_nat_gt (C / (2 * D η))
  have p := regular
  have t := (div_lt_iff₀ (by positivity : 0 < 2 * D η)).mp hL
  refine ⟨L,fun i => ?_⟩
  obtain ⟨w,hw⟩ := fills_powers (L*(output i+1))
  have low (z : Bar.C E 3) (hz : Bar.bd E 2 z = mark (peripheral L (output i)) longitude) :
      (output i:ℝ) ≤ ‖z‖ := by
    have e := h z
    rw [hz,peripheral,at_peripheral,Nat.cast_succ,Nat.cast_mul,Nat.cast_succ] at e
    apply le_of_mul_le_mul_left _ hC
    have j := mul_le_mul_of_nonneg_right t.le (Nat.cast_nonneg (α:=ℝ) (output i))
    linarith [(neg_le_abs _).trans e]
  obtain ⟨v,f,hv,hf,hx,hn,hp⟩ := norming w hw low
  exact ⟨⟨_,_,v,f,hv,hf,hx,hn,hp⟩,rfl,rfl⟩

end ZeroSeminorm.Vol
