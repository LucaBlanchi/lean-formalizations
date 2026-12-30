module

public import Proofs.TwistReg
public import Proofs.TwistChoice

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable {f : Raw D M}

lemma Reg.lift (h : Reg p ρ n f) (hp : Function.Surjective p) (t : Triv p σ)
    (u : N →+ M) (hu : Inter σ ρ u) (hs : Function.Surjective u) :
    ∃ b, Reg p σ n b ∧ post u b = f := by
  choose s he using hp
  let c (a : M) := if a = 0 then (0:N) else (hs a).choose
  have hc : c 0 = 0 := by simp [c]
  have hc' (a) : u (c a) = a := by
    unfold c; split
    · subst a; exact map_zero _
    exact (hs a).choose_spec
  let b : Raw D N
    | [] => 0
    | a::l => op σ (s a) (c (f ((a::l).map (a⁻¹ * ·))))
  refine ⟨b,⟨?_,?_,rfl⟩,?_⟩
  · intro l hl; cases l with
    | nil => rfl
    | cons a l =>
      have e := h.1 ((a::l).map (a⁻¹ * ·)) (by simpa)
      simp only [b,e,hc,map_zero]
  · intro g l; cases l with
    | nil => exact (map_zero (op σ g)).symm
    | cons a l =>
      change b (List.map (p g * ·) (a::l)) = op σ g (b (a::l))
      have e : (p g*a :: l.map (p g * ·)).map ((p g*a)⁻¹ * ·) =
          (a::l).map (a⁻¹ * ·) := by
        simp only [List.map_cons,inv_mul_cancel,List.map_map]
        rw [show ((p g*a)⁻¹ * ·) ∘ (p g * ·) = (a⁻¹ * ·) from funext fun x => by
          simp [mul_assoc]]
      rw [List.map_cons]
      simp only [b,e,t.same (s (p g*a)) (g*s a) (by rw [he,map_mul,he]),op_mul]
      rfl
  funext l; cases l with
  | nil => exact (map_zero u).trans h.2.2.symm
  | cons a l =>
    rw [post_app]
    have e := h.2.1 (s a) ((a::l).map (a⁻¹ * ·))
    rw [pre,List.map_map,he,show (a * ·) ∘ (a⁻¹ * ·) = id from funext fun x =>
      mul_inv_cancel_left _ _,List.map_id] at e
    change u (op σ (s a) (c _)) = _
    rw [← AddMonoidHom.comp_apply,hu,AddMonoidHom.comp_apply,hc']
    exact e.symm

lemma Reg.preimage {i : N →+ M} (h : Reg p ρ n f) (hi : Inter σ ρ i)
    (hinj : Function.Injective i) (hs : ∀ l, ∃ a, i a = f l) :
    ∃ b, Reg p σ n b ∧ post i b = f := by
  choose b hb using hs
  refine ⟨b,⟨fun l hl => hinj (by rw [hb,h.1 l hl,map_zero]),?_,
    hinj (by rw [hb,h.2.2,map_zero])⟩,funext hb⟩
  intro a l
  apply hinj
  change i (b _) = i (op σ a (b l))
  rw [hb,← AddMonoidHom.comp_apply,hi,AddMonoidHom.comp_apply,hb]
  exact h.2.1 a l

end ProfiniteFibres.Ordinary.Twisted
