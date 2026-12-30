module

public import Proofs.LevelLadder

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
def Stable {G D E : Type} [Group G] [Group D] [Group E] (p : G →* D)
    (u : E →* D) (M : Type) [AddCommGroup M] :=
  ∀ n : ℕ, (∀ f : Raw G M, Cycle n f →
      ∃ b : Raw D M, Cycle n b ∧ Exact n (f - pre p b)) ∧
    (∀ g : Raw D M, Cycle n g → (Exact n (pre p g) ↔ Exact n (pre u g)))

def Stages (A : Type) [CommGroup A] (N m n : ℕ) :=
  (∃ i, Series A N 5 N i ∧ Series A N 5 i m) ∧ (∃ i, Series A N 5 m i ∧ Series A N 5 i n)
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B : Type} [CommGroup A] [Group B] {α : B →* MulAut A}
  {j : RankFour →* A} {m n : ℕ}

variable {D E G M : Type} [Group D] [Group E] [Group G] [AddCommGroup M]
  {N k : ℕ} {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}

lemma Stages.left (h : Stages A N m n) : N ∣ m := by
  obtain ⟨i,h,h'⟩ := h.1; exact h.dvd.trans h'.dvd
lemma Stages.right (h : Stages A N m n) : m ∣ n := by
  obtain ⟨i,h,h'⟩ := h.2; exact h.dvd.trans h'.dvd

lemma stages [IsMulTorsionFree A] (h : Localized j) (hN : N ≠ 0) :
    ∃ m n, n ≠ 0 ∧ Stages A N m n := by
  obtain ⟨i,hi,h₁⟩ := series_exists h hN 5 hN
  obtain ⟨m,hm,h₂⟩ := series_exists h hN 5 hi
  obtain ⟨k,hk,h₃⟩ := series_exists h hN 5 hm
  obtain ⟨n,hn,h₄⟩ := series_exists h hN 5 hk
  exact ⟨m,n,hn,⟨i,h₁,h₂⟩,⟨k,h₃,h₄⟩⟩

theorem stability [IsMulTorsionFree A] (h : Localized j) {w : B} (hw : ∀ b, Commute w b)
    (ha : ∀ a, α w a = a^2) (hU : Wide U N) (hr : Stages A N m n)
    (hp : Level U p m) (hs : Level U s n) (hu : Refines p s u) : Stable p u M := by
  have hd := hr.left
  obtain ⟨⟨i,hi,hi'⟩,⟨k,hk,hk'⟩⟩ := hr
  have hc := canonical U N
  obtain ⟨v,hv⟩ := hc.factor hp hd
  have h₁ : ConeStep (canon U N) p v M := level_cone h hw ha hU (dvd_refl N) hi hi' hc hp hv
  have h₂ : ConeStep p s u M := level_cone h hw ha hU hd hk hk' hp hs hu
  intro l
  constructor
  · intro f hf
    obtain ⟨a,b,ha,hb,hb',ha'⟩ := h₁ (l+1) f 0 hf.regular ⟨Pure.zero,fun _ => rfl,dx_zero⟩
      (by rw [hf.eq,map_zero])
    rw [map_zero] at hb'
    exact ⟨b,hb.cyc hb',a,ha.1,ha.2.1,ha.2.2,ha'⟩
  intro g hg
  constructor
  · rintro ⟨f,hf,hi,hz,he⟩
    obtain ⟨_,b,_,hb,hb',_⟩ := h₂ l f g ⟨hf,hi,hz⟩ hg he
    exact ⟨b,hb.1,hb.2.1,hb.2.2,hb'⟩
  intro h
  change Exact l (res p g)
  rw [← lower_pull hu]; exact h.restr _

end ProfiniteFibres.Ordinary
