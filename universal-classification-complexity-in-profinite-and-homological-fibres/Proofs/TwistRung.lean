module

public import Proofs.TwistLadder

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

lemma trivial_step (h : Refines p q u) (t : Triv p ρ)
    (hv : ∀ f : Raw G M, VCycle p n f → ∃ b, KFixed p b ∧ d b = f) : Step p q u ρ n := by
  intro F _ hF _ _
  obtain ⟨Y,hY,hy,hy'⟩ := spread_exact h.onto (refine_triv h t)
    (refine_diagonal h hF.1) hF.2.1 (fun x => by
      obtain ⟨b,hb,he⟩ := hv _ (hF.2.2 (x.map u))
      exact ⟨b,fun a => hb (h.ι a),he⟩)
  exact ⟨0,Y,Diagonal.zero,rfl,map_zero _,hY,hy,by rw [map_zero,zero_add,hy']⟩

lemma criterion (h : Refines p q u) (t : Triv p ρ) (s : Scaling p M)
    (hp : ∀ n : ℕ, ∀ f : Raw p.ker M, Cycle n f →
      (∀ a : ℕ, Exact n (res (·^a) f - a^n • f)) ∧ (4 < n → Exact n f))
    (hr : ∀ n : ℕ, n < 4 → ∃ r : Weight ρ s.z (s.m^(n+1)), Nonempty (Rooting p q u r.m)) :
    Rung p q u ρ := by
  refine ⟨h,t,s.onto,?_,?_⟩
  · intro n hn
    cases n with
    | zero => exact trivial_step h t fun _ hf => hf.exact_zero
    | succ n =>
      intro F H hF hH he
      obtain ⟨r,⟨k⟩⟩ := hr n (by omega)
      obtain ⟨Z,B,hZ,hB,heB⟩ := obstruction s t hF hH he r
      obtain ⟨Y,hY,hz,hy⟩ := Roots.advance k t hF hZ hB heB (fun f hf => (hp _ f hf).1 _)
      have hh := (Roots.column k t hZ).smul (r.m^n)
      exact ⟨_,Y,hh.1,hh.2.1,hh.vzero,hY,hz,hy⟩
  intro n hn
  exact trivial_step (Refines.identity s.onto) t fun _ hf =>
    hf.exact s.onto ((hp _ _ hf.back).2 hn)

end ProfiniteFibres.Ordinary.Twisted
