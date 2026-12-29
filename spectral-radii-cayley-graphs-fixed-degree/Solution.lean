module
public import Proofs
@[expose] public section
open Real Set Function Filter
namespace SpectralRadii

/-- Upper comparison in the return-word model. -/
theorem single_edge {P : Type} [Group P] (C : Columns P) {E : Set P} {v : P} {n : ℕ}
    (hv : ∀ j, ∃ a : List Letter, a.length = n ∧ Reduced (C.s j) a ∧ disp (C.s j) a = v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/1000)) :
    0 ≤ C.series (insert v E) t - C.series E t ∧
    C.series (insert v E) t - C.series E t ≤ 20000 * t^(4*n+4) * (11/10:ℝ)^(4*n) := by
  exact C.compare_one hv ht

/-- Lower comparison for every finite family of fresh edges. -/
theorem many_edges {P : Type} [Group P] (C : Columns P) {E D : Set P} {n : ℕ} (h : E ⊆ D) (V : Finset P)
    (fresh : ∀ v ∈ V, v ≠ 1 ∧ ¬ edge E 1 v ∧ edge D 1 v)
    (repr : ∀ v ∈ V, ∃ a : List Letter, a.length = n ∧ C.Isolated a ∧ disp (C.s 0) a = v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/1000)) :
    V.card * t^(4*n+4) ≤ C.series D t - C.series E t := by
  exact C.compare_many h V fresh repr ht

/-- A nondegenerate interval for both concrete markings under the inverse minimum formula. -/
theorem interval (cyclic : Bool) (L : Code.Levels) {d c : ℝ} {B : ℝ → ℝ}
    (hd : 100000000 ≤ d) (hn : 100*log d ≤ L.N) (hc : 0 < c)
    (hb : ContinuousOn B (Window d)) :
    ∃ (P : Type) (_ : Group P) (C : Columns P) (r : Color → P) (v : ℕ → P),
      layout cyclic C r ∧ Injective v ∧ range v = catalogue L r ∧
      ∃ m, Minimum (counts (C.words (chooseEdges v))) d c B m ∧
        range m = Icc (m (fun _ => false)) (m (fun _ => true)) ∧
        m (fun _ => false) < m (fun _ => true) := by
  exact realizations cyclic L hd hn hc hb

/-- Passage from the two endpoint assertions to the full interval. -/
theorem full_interval {Y : ℕ → Set ℝ}
    (add : ∀ i j x y, x ∈ Y i → y ∈ Y j → x + y ∈ Y (i+j))
    (pad : ∀ i b : ℕ, ∀ x ∈ Y i, x + b ∈ Y (i+b))
    (free : ∀ j, 2 ≤ j → tree j ∈ Y j)
    (bounds : ∀ d, 2 ≤ d → Y d ⊆ Icc (tree d) d)
    (low : ∀ C : ℝ, 0 < C → ∀ᶠ d : ℕ in atTop, Icc (tree d) (tree d + C) ⊆ Y d)
    (high : ∃ D : ℕ, ∃ ε : ℝ, 0 < ε ∧ Icc ((D : ℝ)-ε) D ⊆ Y D) :
    ∀ᶠ d : ℕ in atTop, Y d = Icc (tree d) d := by
  exact spectrum_from_ends add pad free bounds low high

open Walk
/-- Kassabov and Pak, Open Problem 7.1. All sufficiently large degrees for every prescribed normalized radius. -/
theorem prescribed_radius (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ d : ℕ in atTop, atDegree d x := by
  exact Walk.kassabov_pak x hx

/-- Uniform degree threshold on compact intervals strictly inside (0,1). -/
theorem compact_radii (l u : ℝ) (hl : 0 < l) (hu : u < 1) :
    ∀ᶠ d : ℕ in atTop, ∀ x ∈ Icc l u, atDegree d x := by
  exact Walk.compact_range l u hl hu

/-- Theorem 1 away from two strips of width C/d, plus both endpoints. -/
theorem near_full_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      atDegree d (tree d / d) ∧ atDegree d 1 ∧
        ∀ x ∈ Icc ((tree d + C) / d) (1 - C / d), atDegree d x := by
  exact Walk.interior

/-- Theorem 1. The entire interval in every sufficiently large degree,
with symmetric generating sets and the even-return definition of radius. -/
theorem fixed_degree_range :
    ∀ᶠ d : ℕ in atTop, {x : ℝ | symDegree d x} = Icc (tree d / d) 1 := by
  exact Walk.spectrum

end SpectralRadii
