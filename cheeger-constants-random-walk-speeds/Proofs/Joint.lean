module

public import Proofs.SpeedBounds
public import Mathlib.Topology.Order.Compact

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset

def PairAt (d : ℕ) (c v : ℝ) :=
  ∃ (H : Type) (_ : Group H) (S : Finset H), GoodMark S ∧ S.card = d ∧
    IsGLB {x | ∃ E : Finset H, E.Nonempty ∧ cost S E / (d * (E.card : ℝ)) = x} c ∧
    HasSpeed S v

def SolvableAt (d : ℕ) (v : ℝ) :=
  ∃ (H : Type) (_ : Group H) (S : Finset H), GoodMark S ∧ S.card = d ∧
    derivedSeries H 5 = ⊥ ∧
    IsGLB {x | ∃ E : Finset H, E.Nonempty ∧ cost S E / (d * (E.card : ℝ)) = x} 0 ∧
    HasSpeed S v

variable {d : ℕ} {c v : ℝ}

lemma Track.pair {b : Bool} (a : Track b d (d*c) (d*v)) (p : 0 < d) : PairAt d c v := by
  rcases a with ⟨e,_⟩|⟨_,G,i,S,y,g,t,s,h,e,_⟩
  · omega
  obtain rfl : v = y := mul_left_cancel₀ (by positivity : (d:ℝ) ≠ 0) e
  exact ⟨G,i,S,g,t,(normalized_iff p).mpr s,h⟩

lemma Vertical.solvable (a : Vertical d (d*v)) (p : 0 < d) : SolvableAt d v := by
  rcases a with ⟨e,_⟩|⟨_,G,i,S,y,g,t,s,h,e,dep⟩
  · omega
  obtain rfl : v = y := mul_left_cancel₀ (by positivity : (d:ℝ) ≠ 0) e
  exact ⟨G,i,S,g,t,dep rfl,(normalized_iff p).mpr (by simpa using s),h⟩

lemma SolvableAt.pair (a : SolvableAt d v) : PairAt d 0 v := by
  obtain ⟨G,i,S,g,t,_,s,h⟩ := a
  exact ⟨G,i,S,g,t,s,h⟩

theorem pair_range (c v : ℝ) :
    (∃ d : ℕ, 2 ≤ d ∧ PairAt d c v) ↔
      (c = 0 ∧ v = 0) ∨ (0 ≤ c ∧ c < 1 ∧ 0 < v ∧ v < 1) := by
  constructor
  · rintro ⟨d,p,G,i,S,g,rfl,h,s⟩
    obtain ⟨l,u⟩ := (full_range c).mp ⟨_,p,G,i,S,g,rfl,h⟩
    have d : 0 < S.card := by omega
    have lt := speed_lt_one g d s
    rcases (s.bounds (card_pos.mp d)).1.eq_or_lt with f|f
    · rcases l.eq_or_lt with e|e
      · exact .inl ⟨e.symm,f.symm⟩
      exact False.elim ((positive_speed g d e u ((normalized_iff d).mp h).1 s).ne f)
    exact .inr ⟨l,u,f,lt⟩
  rintro (⟨rfl,rfl⟩|⟨l,u,p,q⟩)
  · obtain ⟨d,m,t⟩ := Vertical.all le_rfl zero_lt_one
    exact ⟨d,m,(t.solvable (by omega)).pair⟩
  rcases l.eq_or_lt with e|e
  · subst c
    obtain ⟨d,m,t⟩ := Vertical.all p.le q
    exact ⟨d,m,(t.solvable (by omega)).pair⟩
  obtain ⟨d,m,t⟩ := ((eventually_ge_atTop 2).and
    (square (lt_min e p) (max_lt u q))).exists
  exact ⟨d,m,(t c ⟨min_le_left ..,le_max_left ..⟩ v
    ⟨min_le_right ..,le_max_right ..⟩).pair (by omega)⟩

theorem solvable_range (v : ℝ) :
    (∃ d : ℕ, 2 ≤ d ∧ SolvableAt d v) ↔ 0 ≤ v ∧ v < 1 := by
  constructor
  · rintro ⟨d,p,a⟩
    rcases (pair_range 0 v).mp ⟨_,p,a.pair⟩ with ⟨_,e⟩|⟨_,_,p,q⟩
    · simp [e]
    exact ⟨p.le,q⟩
  rintro ⟨p,q⟩
  obtain ⟨d,m,t⟩ := Vertical.all p q
  exact ⟨d,m,t.solvable (by omega)⟩

theorem solvable_compact {a b : ℝ} (p : 0 < a) (q : b < 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ v ∈ Set.Icc a b, SolvableAt d v := by
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop 0,Vertical.compact p q] with d hd h
  exact fun v hv => (h v hv).solvable hd

theorem pair_compact {K : Set (ℝ × ℝ)} (k : IsCompact K)
    (sub : K ⊆ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ z ∈ K, PairAt d z.1 z.2 := by
  rcases K.eq_empty_or_nonempty with e|ne
  · subst K; simp
  obtain ⟨x,hx,l⟩ := k.exists_isMinOn ne (continuous_fst.min continuous_snd).continuousOn
  obtain ⟨y,hy,u⟩ := k.exists_isMaxOn ne (continuous_fst.max continuous_snd).continuousOn
  have p := lt_min (sub hx).1.1 (sub hx).2.1
  have q := max_lt (sub hy).1.2 (sub hy).2.2
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop 0,square p q] with d hd h
  intro z hz
  have a : min x.1 x.2 ≤ min z.1 z.2 := l hz
  have b : max z.1 z.2 ≤ max y.1 y.2 := u hz
  exact (h z.1 ⟨a.trans (min_le_left ..),(le_max_left ..).trans b⟩ z.2
    ⟨a.trans (min_le_right ..),(le_max_right ..).trans b⟩).pair hd

end Cheeger.Speed
