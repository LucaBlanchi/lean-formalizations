module
public import Proofs.Regular
@[expose] public section
noncomputable section
namespace Cheeger
open Finset
variable {G : Type} [Group G]

open Classical

def Spectrum (d : ℕ) (c : ℝ) :=
  ∃ (H : Type) (_ : Group H) (S : Finset H), GoodMark S ∧ S.card = d ∧
    IsGLB {x | ∃ F : Finset H, F.Nonempty ∧ cost S F / (d * (F.card : ℝ)) = x} c

theorem normalized {d : ℕ} (p : 0 < d) {c : ℝ} (h : Realized d (d*c)) : Spectrum d c := by
  obtain ⟨H,inst,S,hs,hc,hl,hu⟩ := h
  refine ⟨H,inst,S,hs,hc,?_,?_⟩
  · rintro _ ⟨F,m,rfl⟩
    have := card_pos.mpr m
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [hl F]
  intro y hy
  by_contra! hlt
  obtain ⟨F,hF,le⟩ := hu (d*(y-c)/2) (by have := sub_pos.mpr hlt; positivity)
  have := card_pos.mpr hF
  have b : y ≤ cost S F / (d * (F.card : ℝ)) := hy ⟨F,hF,rfl⟩
  have a : 0 < d*(y-c)*(F.card : ℝ) := by have := sub_pos.mpr hlt; positivity
  linarith [(le_div_iff₀ (by positivity)).mp b]

theorem interval {d : ℕ} (hd : 6 ≤ d) {c : ℝ} (lo : 1 ≤ d*c) (hi : d*c ≤ d-4) :
    Spectrum d c := by
  apply normalized (by omega)
  let x := d*c
  let k := min (d-6) (⌊x⌋₊ - 1)
  have hx : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa [x] using lo)
  have kl : (k : ℝ) + 1 ≤ x := by
    have h : k + 1 ≤ ⌊x⌋₊ := by unfold k; omega
    exact (by exact_mod_cast h : (k : ℝ) + 1 ≤ ⌊x⌋₊).trans (Nat.floor_le (by unfold x; linarith))
  have ku : x ≤ (k : ℝ) + 2 := by
    by_cases h : k = d-6
    · rw [h,Nat.cast_sub hd]; unfold x; push_cast; linarith
    have e : k+1 = ⌊x⌋₊ := by unfold k at *; omega
    have hh := Nat.lt_floor_add_one x
    rw [← e,Nat.cast_add,Nat.cast_one] at hh
    linarith
  have h := ((Realized.four (x-k) (by linarith) (by linarith)).prod (Realized.tree k)).prod
    (Realized.zero (d-(4+(k+2))))
  rw [sub_add_cancel,add_zero,show 4+(k+2)+(d-(4+(k+2))) = d by unfold k; omega] at h
  exact h

theorem compact_range {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ c ∈ Set.Icc a b, Spectrum d c := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/a)
  obtain ⟨m,hm⟩ := exists_nat_gt (4/(1-b))
  refine ⟨n+m+6,?_⟩
  intro d hd c hc
  apply interval (by omega)
  · have h : (n : ℝ)*a ≤ d*c := mul_le_mul (by exact_mod_cast (show n ≤ d by omega))
      hc.1 ha.le (by positivity)
    exact le_trans ((div_lt_iff₀ ha).mp hn).le h
  have h : (m : ℝ)*(1-b) ≤ d*(1-c) := mul_le_mul (by exact_mod_cast (show m ≤ d by omega))
    (by linarith [hc.2]) (by linarith) (by positivity)
  linarith [(div_lt_iff₀ (by linarith : 0 < 1-b)).mp hm]

theorem full_range (c : ℝ) : (∃ d : ℕ, 2 ≤ d ∧ Spectrum d c) ↔ 0 ≤ c ∧ c < 1 := by
  constructor
  · rintro ⟨d,hd,H,inst,S,hs,sz,lo,hi⟩
    constructor
    · apply hi
      rintro _ ⟨F,_,rfl⟩
      exact div_nonneg (sum_nonneg fun s _ => by unfold outside; positivity) (by positivity)
    obtain ⟨s,m⟩ := card_pos.mp (by omega : 0 < S.card)
    let F : Finset H := {s,1}
    have hf : F.Nonempty := ⟨1,by simp [F]⟩
    have hpos : 0 < ∑ t ∈ S, inside t F := by
      refine sum_pos' (fun t _ => by unfold inside; positivity) ⟨s,m,?_⟩
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨1,by simp [F]⟩)
    have h : c ≤ cost S F / (d * (F.card : ℝ)) := lo ⟨F,hf,rfl⟩
    have eq := costs S F
    rw [sz] at eq
    have := card_pos.mpr hf
    exact lt_of_le_of_lt h ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  rintro ⟨hc,hl⟩
  rcases hc.eq_or_lt with rfl|hp
  · exact ⟨2,le_rfl,normalized (by decide) (by simpa using Realized.zero 2)⟩
  obtain ⟨D,h⟩ := compact_range hp hl
  exact ⟨D+2,by omega,h _ (by omega) _ ⟨le_rfl,le_rfl⟩⟩

end Cheeger
