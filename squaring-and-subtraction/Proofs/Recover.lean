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

theorem from_shadow {N : ℕ} (h : Chain a (t+C))
    (sh : Shadow a b (t+C) K) (hb : b (t+C) = tower t ^ 4)
    (hclose : a (t+C) * tower (t-2) < b (t+C) * (tower (t-2)+1))
    (hf : (exceptional a (t+C)).card ≤ N)
    (hr : required C (3*N) (C+2) + K ≤ t+C)
    (hl : s + required C (3*N) (C+2) < t)
    (hB : 2 ≤ B) (hBs : B ≤ tower s)
    (hmod : ∀ X, PowerTwo X → B < X → X ≤ tower t → a (t+C) % X = B) :
    length B ≤ C + s + required C (3*N) (C+2) := by
  let L := required C (3*N) (C+2)
  obtain ⟨S,hS,hq⟩ := h.marked
  obtain ⟨d,c,hd,hc,len,hgap⟩ := quiet_gap
    (show required C (3*N) (C+2) + (t+C-L) ≤ t+C by unfold L; omega) S (by omega)
  have hd' : d ≤ c := by omega
  have hc' : c ≤ t+C := by omega
  have quiet := hq d c hc' hgap
  obtain ⟨pc,hh⟩ := exact_cut h sh hb hclose quiet (by unfold L at hd; omega)
    (by omega) hc' (by omega) hd'
  have hsmall := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans_lt hh
  have tl : tower t ≤ a (t+C) :=
    (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans (hb.ge.trans (sh.1 _ le_rfl).2)
  have hbc : B < a c := by
    by_contra! no
    have hdz : high a d ≤ B :=
      ((Nat.le_self_pow (by positivity : 2^(t+C-c) ≠ 0) _).trans hsmall.le).trans no
    have gt : tower t ≤ tower (s+(t+C-d)) := by
      rw [tower_add]
      exact ((tl.trans (le_high le_rfl)).trans (h.suffix (hd'.trans hc'))).trans
        (Nat.pow_le_pow_left (hdz.trans hBs) _)
    have := tower_le.mp gt
    unfold L at hd
    omega
  have eq := hmod _ pc hbc
    (((le_high le_rfl).trans (h.size hc')).trans (tower_mono (by omega)))
  have := cost_of_constant h tl quiet hd' hc' hsmall hB hBs eq
  unfold L at hd
  omega

end AMC
