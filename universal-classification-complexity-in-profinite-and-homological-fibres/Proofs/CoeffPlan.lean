module

public import Proofs.CoeffDual
public import Proofs.DualEquations
public import Proofs.TwistWidth

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B D E G M : Type} [CommGroup A] [Group B] [Group D] [Group E] [Group G]
  [AddCommGroup M] {α : B →* MulAut A} {j : RankFour →* A} {m n N k : ℕ}
  {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}
  {ρ : Act U M} {w : B} {hU : Wide U N}
variable {β : B →* MulAut A} {V : Subgroup (Ext β)} {hV : Wide V N}
  {τ : Act V M} {p' : V →* D} {s' : V →* E}

lemma Kills.dual (ht : Kills ρ N) : Kills (Twisted.dual ρ Circle) N :=
  fun a h => dual_one (ht a h)

lemma Agrees.dual (he : Agrees ρ hU τ hV w) :
    Agrees (Twisted.dual ρ Circle) hU (Twisted.dual τ Circle) hV w := by
  refine ⟨?_,dual_match he.2⟩
  intro x; obtain ⟨y,hy⟩ := he.1 x
  exact ⟨y,dual_match hy⟩

variable [IsMulTorsionFree A] (h : Localized j)
  (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2)
  (hb : ∀ a, β w a = a^2) (ht : Kills τ N) (he : Agrees ρ hU τ hV w)
include h hw

include ha in
lemma plans {I : Type} [Finite I] {L : I → Subgroup (Ext α)} {X : I → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, AddGroup.FG (X i)]
    (hL : ∀ i, Wide (L i) N) (hN : N ≠ 0)
    {r : ∀ i, Act (L i) (X i)} (ht : ∀ i, Kills (r i) N) (hm : m ≠ 0) (hd : N ∣ m) :
    ∃ n, n ≠ 0 ∧ ∀ i, Plan (dual (r i) Circle) (hL i) w 5 m n := by
  let := Fintype.ofFinite I
  choose f hf hr using fun i => plan_exists h hw ha (hL i) hN (ht i).dual
    (dual_code (r i)).some 5 hm hd
  exact ⟨∏ i, f i,Finset.prod_ne_zero_iff.mpr fun i _ => hf i,
    fun i => (hr i).up (Finset.dvd_prod_of_mem f (Finset.mem_univ i))⟩

include hb ht he in
lemma dual_stable (hl : Plan (dual ρ Circle) hU w 5 N m) (hr : Plan (dual ρ Circle) hU w 5 m n)
    (hp : Level V p' m) (hs : Level V s' n) (hu : Refines p' s' u) : Stable p' s' u (dual τ Circle) := by
  have : Module.Injective ℤ Circle := (Module.Baer.of_divisible _).injective
  have hc := canonical V N
  obtain ⟨v,hv⟩ := hc.factor hp hl.dvd
  have h₁ := (ladder_at h hw hb ht.dual he.dual (dvd_refl N) hl hc hp hv).cone
  have h₂ := (ladder_at h hw hb ht.dual he.dual hl.dvd hr hp hs hu).cone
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
