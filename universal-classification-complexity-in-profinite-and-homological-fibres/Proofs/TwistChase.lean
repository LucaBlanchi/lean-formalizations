module

public import Proofs.TwistCone
public import Proofs.TwistLift
public import Proofs.CoefficientLift

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}
variable {Q : Type} [AddCommGroup Q] {τ : Act G Q}
variable (φ : N →+ Q) (hq : Function.Surjective φ)
variable (hφ : Inter σ τ φ)
include hq hφ in
lemma clean_later (tt : Triv p σ) (hu : Refines p q u) (hc : ConeStep p q u τ)
    (x : Raw G N) (y : Raw D N) (hx : Reg (MonoidHom.id G) σ n x) (hy : Reg p σ (n+1) y)
    (hy' : d (post φ y) = 0) (hx' : d (post φ x) = - res p (post φ y)) :
    ∃ a b, Reg (MonoidHom.id G) σ n a ∧ Reg q σ (n+1) b ∧ post φ a = 0 ∧ post φ b = 0 ∧
      d b = res u (d y) ∧ d a + res q b = d x + res p y := by
  obtain ⟨c,t,hc,ht,ht',hc'⟩ := hc n _ _ (hx.map hφ).neg ((hy.map hφ).cyc hy')
    (by rw [map_neg,hx',neg_neg])
  obtain ⟨C,hC,eC⟩ := hc.lift (fun x => ⟨x,rfl⟩) (fun a => by rw [show a.val = 1 from a.property,map_one]) φ hφ hq
  obtain ⟨T,hT,eT⟩ := ht.lift hu.onto (refine_triv hu tt) φ hφ hq
  refine ⟨x + res q T + d C,res u y - d T,(hx.add (hT.restr q (fun _ => rfl))).add hC.der',
    (hy.restr u hu.agree).sub hT.der,?_,?_,?_,?_⟩
  · rw [map_add,map_add,post_res,post_d,eT,eC,hc']; abel
  · rw [map_sub,post_res,post_d,eT,ht',sub_self]
  · rw [map_sub,dd,sub_zero,res_d]
  rw [map_add,map_add,map_sub,dd,res_d,lower_pull hu]; abel

lemma later_chase (t : Triv q σ) (i : M →+ N) (φ : N →+ Q)
    (hi' : Inter ρ σ i) (hφ : Inter σ τ φ)
    (hi : Function.Injective i) (hq : Function.Surjective φ)
    (he : ∀ y, φ y = 0 ↔ ∃ x, i x = y)
    {R : Type} [Group R] {r : G →* R} {v : R →* E} (hv : Refines q r v)
    (hN : ConeStep p q u σ) (hQ : ConeStep q r v τ) : ConeStep p r (u.comp v) ρ := by
  intro n f g hf hg e
  have hh := hN n _ _ (hf.map hi') ((hg.1.map hi').cyc (by
    rw [← post_d,hg.eq,map_zero])) (by rw [← post_d,e,post_res])
  obtain ⟨x,y,hx,hy,hy',hx'⟩ := hh
  cases n with
  | zero =>
    have hz : res u g = 0 := post_inj i hi (by rw [post_res,← hy',hy.vanish,map_zero,map_zero])
    exact ⟨0,0,Reg.zero,Reg.zero,by rw [show res (u.comp v) g = res v (res u g) from (res_res v u g).symm,hz,map_zero,map_zero],
      by rw [hf.vanish,map_zero,map_zero,sub_zero]⟩
  | succ n =>
    obtain ⟨a,b,ha,hb,ea,eb,hb',ha'⟩ := clean_later φ hq hφ t hv hQ x y (n:=n) hx hy
      (by rw [← post_d,hy',post_res,composite_zero i φ he,map_zero])
      (by rw [← post_d,hx',map_sub,post_res,composite_zero i φ he,zero_sub])
    obtain ⟨u,hu,eu⟩ := ha.preimage hi' hi (fun l => (he _).mp (congrFun ea l))
    obtain ⟨v,hv,ev⟩ := hb.preimage hi' hi (fun l => (he _).mp (congrFun eb l))
    refine ⟨u,v,hu,hv,post_inj i hi ?_,post_inj i hi ?_⟩
    · rw [post_d,ev,hb',hy',post_res,res_res]; rfl
    rw [post_d,eu,map_sub,post_res,ev]
    rw [hx',sub_add_cancel] at ha'
    exact eq_sub_of_add_eq ha'


end ProfiniteFibres.Ordinary.Twisted
