module

public import Proofs.Ladder

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D E M : Type} [Group G] [Group D] [Group E] [AddCommGroup M]
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable {m : ℕ}

lemma trivial_step (h : Refines p q u) (hv : ∀ f : Raw G M, VCycle p n f →
    ∃ b, KFixed p b ∧ d b = f) : LiftStep p q u M n := by
  intro F _ hF _ _
  obtain ⟨Y,hY,hy,hy'⟩ := spread_exact h.onto (h.equi hF.1) hF.2.1
    (fun x => by
      obtain ⟨b,hb,he⟩ := hv _ (hF.2.2 (x.map u))
      exact ⟨b,fun a => hb (h.ι a),he⟩)
  exact ⟨0,Y,Equi.zero,rfl,map_zero _,hY,hy,by rw [map_zero,zero_add,hy']⟩

lemma criterion (h : Refines p q u) (s : Scaling p M) (hm : 1 < s.m)
    (hp : ∀ n : ℕ, ∀ f : Raw p.ker M, Cycle n f →
      (∀ a : ℕ, Exact n (res (·^a) f - a^n • f)) ∧ (4 < n → Exact n f))
    (hr : ∀ n : ℕ, n < 4 → Nonempty (Rooting p q u (s.m^(n+1)-1))) :
    Rung p q u M := by
  refine ⟨h,s.onto,?_,?_⟩
  · intro n hn
    cases n with
    | zero => exact trivial_step h fun _ hf => hf.exact_zero
    | succ n =>
      intro F H hF hH he
      obtain ⟨B,hB,_,heB⟩ := s.obstruction hF hH he
        (one_lt_pow₀ hm (Nat.succ_ne_zero n)).le
      let r := (hr n (by omega)).some
      have hk := hF.step _ s.hw
      obtain ⟨Y,hY,hz,hy⟩ := r.advance hF hk hB heB (fun f hf => (hp _ f hf).1 _)
      have hZ := (r.column hk).smul ((s.m^(n+1)-1)^n)
      exact ⟨_,Y,hZ.1,hZ.2.1,hZ.vzero,hY,hz,hy⟩
  intro n hn
  exact trivial_step (Refines.identity s.onto) fun _ hf =>
    hf.exact s.onto ((hp _ _ hf.back).2 hn)

end ProfiniteFibres.Ordinary
