module

public import Proofs.TwistTransport

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
def Stable {G D E M : Type} [Group G] [Group D] [Group E] [AddCommGroup M]
    (p : G →* D) (s : G →* E) (u : E →* D) (ρ : Act G M) :=
  ∀ n : ℕ, (∀ f : Raw G M, Cyc (MonoidHom.id G) ρ n f →
      ∃ b : Raw D M, Cyc p ρ n b ∧ Bound (MonoidHom.id G) ρ n (f - pre p b)) ∧
    (∀ g : Raw D M, Cyc p ρ n g →
      (Bound (MonoidHom.id G) ρ n (pre p g) ↔ Bound s ρ n (pre u g)))
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B D E G M : Type} [CommGroup A] [Group B] [Group D] [Group E] [Group G]
  [AddCommGroup M] {α : B →* MulAut A} {j : RankFour →* A} {m n N k : ℕ}
  {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}
  {ρ : Act U M} {w : B} {hU : Wide U N}
variable {β : B →* MulAut A} {V : Subgroup (Ext β)} {hV : Wide V N}
  {τ : Act V M} {p' : V →* D} {s' : V →* E}

def Pair (ρ : Act U M) (hU : Wide U N) (w : B) (m n : ℕ) :=
  ∃ d i, Separates M d ∧ Plan (envAct ρ d) hU w 5 m i ∧ Plan (cokAct ρ d) hU w 5 i n

lemma Pair.dvd (h : Pair ρ hU w m n) : m ∣ n := by
  obtain ⟨_,_,_,ha,hb⟩ := h; exact ha.dvd.trans hb.dvd

variable [IsMulTorsionFree A] (h : Localized j)
  (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2)
  (hb : ∀ a, β w a = a^2) (ht : Kills τ N) (he : Agrees ρ hU τ hV w)
include h hw

include ha in
lemma pair_exists [AddGroup.FG M] (hU : Wide U N) (hN : N ≠ 0) (ht : Kills ρ N)
    (hm : m ≠ 0) (hd : N ∣ m) : ∃ n, n ≠ 0 ∧ Pair ρ hU w m n := by
  obtain ⟨d,hz,hs⟩ := separator M
  obtain ⟨i,hi,h₁⟩ := plan_exists h hw ha hU hN (ht.env d) (env_code ρ d hz).some 5 hm hd
  obtain ⟨n,hn,h₂⟩ := plan_exists h hw ha hU hN (ht.cok d) (cok_code ρ d hz).some 5 hi (hd.trans h₁.dvd)
  exact ⟨n,hn,d,i,hs,h₁,h₂⟩

include hb ht he

lemma at_pair (hN : N ∣ m) (hr : Pair ρ hU w m n)
    (hp : Level V p' m) (hs : Level V s' n) (hu : Refines p' s' u) : ConeStep p' s' u τ := by
  obtain ⟨d,i,hd,hi,hj⟩ := hr
  have hc := canonical V i
  obtain ⟨v,hv⟩ := hp.factor hc hi.dvd
  obtain ⟨t,ht'⟩ := hc.factor hs hj.dvd
  rw [hu.unique (hv.comp ht')]
  let q := QuotientAddGroup.mk' (incl M d).range
  have : Module.Injective ℤ (Env M d) := (Module.Baer.of_divisible (Env M d)).injective
  let : DivisibleBy (Coker M d) ℤ :=
    Function.Surjective.divisibleBy q QuotientAddGroup.mk_surjective (fun a n => map_zsmul q n a)
  have : Module.Injective ℤ (Coker M d) := (Module.Baer.of_divisible (Coker M d)).injective
  exact descend τ d hd (ht.triv hc (hN.trans hi.dvd)) ht'
    (ladder_at h hw hb (ht.env d) (he.env d) hN hi hp hc hv)
    (ladder_at h hw hb (ht.cok d) (he.cok d) (hN.trans hi.dvd) hj hc hs ht')

lemma stability (hl : Pair ρ hU w N m) (hr : Pair ρ hU w m n)
    (hp : Level V p' m) (hs : Level V s' n) (hu : Refines p' s' u) : Stable p' s' u τ := by
  have hc := canonical V N
  obtain ⟨v,hv⟩ := hc.factor hp hl.dvd
  have h₁ := at_pair h hw hb ht he (dvd_refl N) hl hc hp hv
  have h₂ := at_pair h hw hb ht he hl.dvd hr hp hs hu
  intro l
  constructor
  · intro f hf
    obtain ⟨a,b,ha,hb,hb',ha'⟩ := h₁ (l+1) f 0 hf.1 Cyc.zero (by rw [hf.eq,map_zero])
    rw [map_zero] at hb'
    exact ⟨b,hb.cyc hb',a,ha,ha'⟩
  intro g hg
  constructor
  · rintro ⟨f,hf,hf'⟩
    obtain ⟨_,b,_,hb,hb',_⟩ := h₂ l f g hf hg hf'
    exact ⟨b,hb,hb'⟩
  rintro ⟨b,hb,hb'⟩
  change d b = res u g at hb'
  refine ⟨_,hb.restr s' (fun _ => rfl),?_⟩
  change d (res s' b) = res p' g
  rw [← res_d,hb',lower_pull hu]

end ProfiniteFibres.Ordinary.Twisted
