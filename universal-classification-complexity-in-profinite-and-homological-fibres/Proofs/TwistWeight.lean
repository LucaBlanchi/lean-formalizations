module

public import Proofs.TwistScaling

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

structure Weight (ρ : Act G M) (z : G) (l : ℕ) where
  m : ℕ
  nz : m ≠ 0
  b : M →+ M
  inter : Inter ρ ρ b
  eq : ∀ a, b (l • a - op ρ z a) = m • a

omit [Group G] [Group D] in
lemma act_d (b : M →+ N) (F : Mix D G M) :
    applyTo b (d F) = d (applyTo b F) := post_d _ _

omit [Group G] [Group D] in
lemma act_nil (b : M →+ N) (h : F [] = 0) : applyTo b F [] = 0 := by
  rw [applyTo,post_app,h,map_zero]

lemma obstruction (s : Scaling p M) (t : Triv p ρ)
    (h : Row p ρ n F) (hH : Diagonal p ρ H) (he : d F = v H)
    (r : Weight ρ s.z (s.m^n)) :
    ∃ Z B, Row p ρ n Z ∧ Diagonal p ρ B ∧ v B = r.m • F - d Z := by
  obtain ⟨L,hL,_,hv⟩ := effect s t h
  let a := op ρ s.z
  have ha := inter_z s t
  refine ⟨_,_,((h.step t _ s.hw).act ha t).act r.inter t,
    (((hH.step _ s.hw).act ha).sub hL).act r.inter,?_⟩
  have e := prism id s.w F
  rw [res_id] at e
  have hh : applyTo r.b (s.m^n • F - applyTo (op ρ s.z) F) = r.m • F :=
    funext fun _ => funext fun _ => r.eq _
  have hx : v (applyTo a (K id s.w H) - L) =
      (s.m^n • F - applyTo a F) - d (applyTo a (K id s.w F)) := by
    rw [map_sub,← act_v,vk,← he,hv,eq_sub_of_add_eq' e,← act_d]
    unfold a
    rw [map_sub,map_sub]; abel
  rw [← act_v,hx,map_sub,act_d]
  exact congrArg (· - _) hh

end ProfiniteFibres.Ordinary.Twisted
