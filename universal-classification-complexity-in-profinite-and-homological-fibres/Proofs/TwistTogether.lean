module

public import Proofs.CoeffPlan

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B D E G M : Type} [CommGroup A] [Group B] [Group D] [Group E] [Group G]
  [AddCommGroup M] {α : B →* MulAut A} {j : RankFour →* A} {m n N k : ℕ}
  {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}
  {ρ : Act U M} {w : B} {hU : Wide U N}

lemma series_up (hr : Series A N k m n) {l : ℕ} (hd : n ∣ l) : Series A N k m l := by
  induction k generalizing m with
  | zero => exact hr.dvd.trans hd
  | succ k ih =>
    obtain ⟨i,hi,hk⟩ := hr
    exact ⟨i,hi,ih hk⟩

variable {I : Type} [Finite I] {L : I → Subgroup (Ext α)} {X : I → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, AddGroup.FG (X i)] {r : ∀ i, Act (L i) (X i)}

lemma together [IsMulTorsionFree A] (h : Localized j) (hw : ∀ b, Commute w b)
    (ha : ∀ a, α w a = a^2) (hL : ∀ i, Wide (L i) N) (hN : N ≠ 0)
    (ht : ∀ i, Kills (r i) N) (hm : m ≠ 0) (hd : N ∣ m) :
    ∃ n, n ≠ 0 ∧ m ∣ n ∧ (∃ i, Series A N 5 m i ∧ Series A N 5 i n) ∧
      ∀ i, Pair (r i) (hL i) w m n ∧ Plan (dual (r i) Circle) (hL i) w 5 m n := by
  obtain ⟨i,hi,h₁⟩ := series_exists h hN 5 hm
  obtain ⟨a,ha',h₂⟩ := series_exists h hN 5 hi
  obtain ⟨b,hb,hb',hr⟩ := pairs h hw ha hL hN ht hm hd
  obtain ⟨c,hc,hs⟩ := plans h hw ha hL hN ht hm hd
  have ha'' : a ∣ a*b*c := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hb'' : b ∣ a*b*c := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  exact ⟨a*b*c,mul_ne_zero (mul_ne_zero ha' hb) hc,hb'.trans hb'',
    ⟨i,h₁,series_up h₂ ha''⟩,fun j => ⟨(hr j).up hb'',(hs j).up (dvd_mul_left _ _)⟩⟩

end ProfiniteFibres.Ordinary.Twisted
