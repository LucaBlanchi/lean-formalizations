module

public import Proofs.Constant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bounded offset for a family close to a monomial forces its constant term
to have bounded defect, uniformly in the chosen constant. -/
@[expose] public section
namespace AMC
open Filter Set Topology

variable {a b : ℕ → ℕ} {r c d K B C s t : ℕ}

theorem tower_big (t : ℕ) : 2 ≤ tower t := Nat.le_self_pow (by positivity) _
theorem tower_mono {u v : ℕ} (h : u ≤ v) : tower u ≤ tower v :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem tower_add (u v : ℕ) : tower (u+v) = tower u ^ (2^v) := by
  unfold tower
  rw [pow_add,pow_mul]

theorem PowerTwo.pow {x : ℕ} (hx : PowerTwo x) (j : ℕ) : PowerTwo (x^j) := by
  obtain ⟨i,rfl⟩ := hx
  exact ⟨i*j,(pow_mul _ _ _).symm⟩

theorem tower_lg (t : ℕ) : lg (tower t) = 2^t := by
  rw [tower,lg_pow,lg_two]
  push_cast
  ring

theorem longer {n : ℕ} (hn : 0 < n) (hr : length n ≤ r) : Reaches n r := by
  induction r, hr using Nat.le_induction with
  | base => exact minimal hn
  | succ _ _ ih => exact ih.pad

theorem tower_reaches (t : ℕ) : Reaches (tower t) (1+t) :=
  ((show Reaches 1 0 from ⟨fun _ => 1,⟨rfl,by simp⟩,rfl⟩).next).squares t


theorem tower_chain (t : ℕ) :
    ∃ a : ℕ → ℕ, Chain a (1+t) ∧ ∀ j ≤ t, a (1+j) = tower j := by
  induction t with
  | zero =>
    obtain ⟨a,ha,e⟩ := tower_reaches 0
    exact ⟨a,ha,fun j hj => by rw [show j = 0 by omega]; exact e⟩
  | succ t ih =>
    obtain ⟨a,ha,e⟩ := ih
    obtain ⟨b,hb,hba,eb⟩ := ha.append (le_refl _) (le_refl _) (.inr rfl)
    refine ⟨b,hb,fun j hj => ?_⟩
    by_cases h : j ≤ t
    · rw [hba _ (by omega),e _ h]
    rw [show j = t+1 by omega,← add_assoc,eb,e t le_rfl,tower_add,pow_one,sq]
theorem tower_strict : StrictMono tower :=
  fun _ _ h => Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) h)

theorem tower_le {i j : ℕ} : tower i ≤ tower j ↔ i ≤ j := tower_strict.le_iff_le

theorem cost_of_constant (h : Chain a r) (ht : tower t ≤ a r)
    (hq : Quiet a r d c) (hd : d ≤ c) (hc : c ≤ r)
    (hx : (high a d)^(2^(r-c)) < a c)
    (hB : 2 ≤ B) (hBs : B ≤ tower s) (hmod : a r % a c = B) :
    length B + t ≤ r+s+(r-c) := by
  obtain ⟨p,l,hl,hp,hm,hu⟩ := h.prefix (hd.trans hc) hB
  have bound : tower t ≤ tower (s+(d-l)+(r-d)) := by
    rw [tower_add,tower_add]
    exact ((ht.trans (le_high le_rfl)).trans (h.suffix (hd.trans hc))).trans
      (Nat.pow_le_pow_left (hu.trans (Nat.pow_le_pow_left hBs _)) _)
  have size := tower_le.mp bound
  obtain ⟨q,m,hms,hq',hv⟩ := hq.specialize hc rfl hx hp hm
  obtain ⟨u,hul,eu⟩ := hv r le_rfl (.inr hc) (by omega) hmod.le
  have hr : Reaches B u := ⟨q,hq'.take hul,eu.trans hmod⟩
  have := hr.le
  omega

end AMC
