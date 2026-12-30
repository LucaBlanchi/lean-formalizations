module

public import Proofs.TwistRoots
public import Proofs.OrdinaryComparison

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable {m : ℕ}

def Step (p : G →* D) (q : G →* E) (u : E →* D) (ρ : Act G M) (n : ℕ) :=
  ∀ (F H : Mix D G M), Row p ρ n F → Diagonal p ρ H → d F = v H →
    ∃ Z Y, Diagonal q ρ Z ∧ Z [] = 0 ∧ v Z = 0 ∧ Diagonal q ρ Y ∧ Y [] = 0 ∧ res u F = d Z + v Y

lemma Roots.restrict (h : Rooting p q u m) (hF : Row p ρ n F)
    (hp : ∀ f : Raw p.ker M, Cycle n f → Exact n (res (·^m) f - m^n • f)) (x : List E) :
    Exact n (res q.ker.subtype (res u F x) -
      m^n • res h.r (res p.ker.subtype (res u F x))) := by
  let f := res u F x
  have hf : VCycle p n f := hF.2.2 _
  have e := (hp _ hf.back).restr h.r
  rw [map_sub,map_nsmul,res_res,show (·^m) ∘ h.r = h.toRefines.ι from funext h.root,res_res] at e
  exact e

lemma Roots.advance (h : Rooting p q u m) (t : Triv p ρ) (hF : Row p ρ (n+1) F)
    {Z B : Mix D G M} (hZ : Row p ρ (n+1) Z) (hB : Diagonal p ρ B)
    (he : v B = m • F - d Z)
    (hp : ∀ f : Raw p.ker M, Cycle (n+1) f → Exact (n+1) (res (·^m) f - m^(n+1) • f)) :
    ∃ Y, Diagonal q ρ Y ∧ Y [] = 0 ∧ res u F = d (m^n • h.S Z) + v Y := by
  have hc := (refine_row h.toRefines hF t).sub (((Roots.column h t hZ).smul (m^n)).hor (refine_triv h.toRefines t))
  suffices ∀ x, ∃ f, KFixed q f ∧ d f = (res u F - d (m^n • h.S Z)) x by
    obtain ⟨Y,hY,hy,hy'⟩ := spread_exact h.onto (refine_triv h.toRefines t) hc.1 hc.2.1 this
    exact ⟨Y,hY,hy,by rw [hy',add_sub_cancel]⟩
  intro x
  apply (hc.2.2 x).exact h.onto
  rw [Pi.sub_apply,map_nsmul,Pi.smul_apply,map_sub,map_nsmul]
  apply (Roots.restrict h hF hp x).trans
  have hd := (Roots.compare_d h hZ x).symm.smul (m^n)
  rw [nsmul_sub] at hd
  refine Exact.trans ?_ hd
  have hu : Exact (n+1) (res p.ker.subtype ((m • F - d Z) (x.map u))) := by
    let l := x.map u
    refine ⟨crop (n+1) (res p.ker.subtype (B l)),pure_crop _ _,(KFixed.back (hB.ker t l)).crop _,
      by simp [crop],?_⟩
    change d _ = _
    rw [crop_d,← res_d,show d (B l) = _ from congrFun he l]
    exact crop_self ((((hF.smul m).sub (hZ.hor t)).2.2 l).back.1)
  have et := (hu.restr h.r).smul (m^n)
  rw [Pi.sub_apply,Pi.smul_apply,map_sub,map_sub,map_nsmul,map_nsmul,nsmul_sub,
    ← mul_nsmul,← pow_succ'] at et
  exact et

end ProfiniteFibres.Ordinary.Twisted
