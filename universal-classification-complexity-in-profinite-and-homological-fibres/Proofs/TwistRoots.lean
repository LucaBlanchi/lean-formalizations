module

public import Proofs.TwistWeight
public import Proofs.Substitute

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable {m : ℕ}

lemma refine_diagonal (r : Refines p q u) (hF : Diagonal p ρ F) : Diagonal q ρ (res u F) := by
  intro a; funext l
  rw [diag_app,res_apply,List.map_map,show u ∘ (q a * ·) = (p a * ·) ∘ u from
    funext fun x => by simp [r.agree],← List.map_map,hF.val]; rfl

lemma refine_triv (r : Refines p q u) (t : Triv p ρ) : Triv q ρ := fun a => t (r.ι a)

lemma refine_row (r : Refines p q u) (hF : Row p ρ n F) (t : Triv p ρ) :
    Row q ρ n (res u F) :=
  ⟨refine_diagonal r hF.1,hF.2.1,fun x => ⟨(hF.2.2 _).1,
    (refine_diagonal r hF.1).ker (refine_triv r t) x,(hF.2.2 _).2.2⟩⟩

namespace Roots
open Rooting
variable (h : Rooting p q u m)
lemma equi (hF : Row p ρ n F) : Diagonal q ρ (h.S F) := by
  intro a; funext l; rw [diag_app,post_app]
  cases l with
  | nil => rw [List.map_nil,Rooting.S,res_apply,List.map_nil,hF.2.1,map_zero,map_zero,map_zero]
  | cons x l =>
    obtain ⟨c,hc⟩ := h.slide x a
    have e := refine_diagonal h.toRefines hF.1
    rw [Rooting.S,Rooting.S,res_res]
    have ht : h.lift (((x::l).map (q a * ·)).headD 1) ∘ (a * ·) =
        (c.val * ·) ∘ ((a * ·) ∘ h.lift x) := funext hc
    rw [ht,← res_res,show res (c.val * ·) (res u F ((x::l).map (q a * ·))) = res u F ((x::l).map (q a * ·))
      from (hF.2.2 _).2.1 c,← res_res,e.val,post_res]; rfl

lemma column (t : Triv p ρ) (hF : Row p ρ n F) : Row q ρ n (h.S F) := by
  refine ⟨equi h hF,?_,fun x => ⟨(hF.2.2 _).1.res _,(equi h hF).ker (refine_triv h.toRefines t) x,?_⟩⟩
  · rw [Rooting.S,res_apply,List.map_nil,hF.2.1,map_zero]
  rw [Rooting.S,← res_d,res_apply,(hF.2.2 _).2.2,map_zero]

lemma compare (hF : Row p ρ n F) (x : List E) :
    Exact n (res q.ker.subtype (h.S F x) -
      res h.r (res p.ker.subtype (res u F x))) := by
  rw [Rooting.S,res_res,res_res]
  let a := p.ker.subtype ∘ h.r
  let b := h.lift (x.headD 1) ∘ q.ker.subtype
  let f := res u F x
  have hf : VCycle p n f := hF.2.2 _
  refine ⟨K a b f,hf.1.step_down _ _,?_,rfl,?_⟩
  · intro c
    change res (c * ·) (K a b f) = _
    have e := congrArg (K a b) (hf.2.1 (h.r c))
    have ea : a ∘ (c * ·) = ((h.r c).val * ·) ∘ a :=
      funext fun y => congrArg Subtype.val (map_mul h.r c y)
    have eb : b ∘ (c * ·) = ((h.r c).val * ·) ∘ b :=
      funext fun _ => h.at_kernel _ c _
    rw [k_res] at e
    rw [res_k,ea,eb]
    exact e
  have e := prism a b f
  rw [hf.2.2,map_zero,add_zero] at e
  exact e

lemma compare_d (hF : Row p ρ n F) (x : List E) :
    Exact n (res q.ker.subtype (d (h.S F) x) -
      res h.r (res p.ker.subtype (res u (d F) x))) := by
  let L := post (res (M:=M) q.ker.subtype) (h.S F) -
    post (res h.r) (post (res p.ker.subtype) (res u F))
  have hl : ∀ x, Exact n (L x) := compare h hF
  suffices ∀ L : Mix E q.ker M, (∀ x, Exact n (L x)) → Exact n (d L x) by
    have he := this L hl
    unfold L at he
    rw [map_sub,← post_d,← post_d,← post_d,← res_d] at he
    exact he
  induction x with
  | nil => exact fun _ _ => Exact.zero
  | cons a x ih =>
    intro H hH; rw [d_cons]; exact (hH _).sub (ih _ (fun y => hH (a::y)))


end Roots

end ProfiniteFibres.Ordinary.Twisted
