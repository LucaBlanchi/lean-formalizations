module

public import Proofs.Scaler

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M : Type} [Group G] [Group D] [AddCommGroup M]
  {p : G →* D} {F H : Mix D G M} {n : ℕ}

lemma Scaling.obstruction (s : Scaling p M) (h : Column p n F) (hH : Equi p H) (he : d F = v H)
    (hm : 1 ≤ s.m^n) :
    ∃ B, Equi p B ∧ B [] = 0 ∧ v B = (s.m^n-1) • F - d (K id s.w F) := by
  obtain ⟨L,hL,hz,hv⟩ := s.effect h
  refine ⟨K id s.w H - L,(hH.step _ s.hw).sub hL,by simp [hz],?_⟩
  have e := prism id s.w F
  rw [res_id] at e
  have he' : (s.m^n-1) • F + F = s.m^n • F := by
    rw [← succ_nsmul,Nat.sub_add_cancel hm]
  rw [map_sub,vk,hv,← he,← he',show K id s.w (d F) = _ from
    (eq_sub_of_add_eq' e)]
  abel

lemma Scaler.eliminate (s : Scaler p M) (h : Column p n F) (hH : Equi p H) (he : d F = v H) :
    ∃ Z Y, Equi p Z ∧ Z [] = 0 ∧ v Z = 0 ∧ Equi p Y ∧ Y [] = 0 ∧ F = d Z + v Y := by
  by_cases hv : ∀ x, ∃ f, KFixed p f ∧ d f = F x
  · obtain ⟨Y,hy,hy0,hyv⟩ := spread_exact s.onto h.1 h.2.1 hv
    exact ⟨0,Y,Equi.zero,rfl,map_zero _,hy,hy0,by rw [map_zero,zero_add,hyv]⟩
  cases n with
  | zero => exact (hv fun x => (h.2.2 x).exact_zero).elim
  | succ n =>
    rcases s.invert n with ha|⟨hm,hi⟩
    · exact (hv fun x => (h.2.2 x).exact s.onto (ha _ (h.2.2 x).back)).elim
    obtain ⟨B,hB,_,heB⟩ := s.obstruction h hH he hm
    obtain ⟨Z,L,hZ,hL,_,heL⟩ := (h.step _ s.hw).divide s.onto hi
    have hc := h.sub hZ.hor
    suffices ∀ x, ∃ f, KFixed p f ∧ d f = (F-d Z) x by
      obtain ⟨Y,hY,hy0,hyv⟩ := spread_exact s.onto hc.1 hc.2.1 this
      exact ⟨Z,Y,hZ.1,hZ.2.1,hZ.vzero,hY,hy0,by rw [hyv,add_sub_cancel]⟩
    have hq : v (B + d L) = (s.m^(n+1)-1) • (F-d Z) := by
      rw [map_add,vd,heB,heL,map_sub,map_nsmul,nsmul_sub]
      abel
    intro x
    exact (hc.2.2 x).cancel s.onto hi ((hB.add hL.hor).ker x) (congrFun hq x)

end ProfiniteFibres.Ordinary
