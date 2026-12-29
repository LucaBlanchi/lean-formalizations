module
public import Proofs.Response
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

abbrev coeff (n : ℕ) := counts ((columns false).words (levels n).selection)
abbrev digits (n : ℕ) := 4 * (levels n).N + 4

theorem coeff_walks (n : ℕ) (hn : 100*log d ≤ (levels n).N) : Walks (coeff n) :=
  ((columns false).returns ((levels n).family false hn).params).walks

theorem coeff_gain (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/1000)) :
    t^digits n ≤ green (coeff n) fullBits t - green (coeff n) blank t := by
  let L := levels n
  let i := Blocks.encode L.width 0 (fun _ => false)
  let v := L.element i
  have he : L.selection blank = ∅ := by ext; simp [Code.Levels.selection,blank]
  have hv : v ∈ L.selection fullBits := ⟨i,rfl,rfl⟩
  have fresh : ∀ a ∈ ({v} : Finset Base),
      a ≠ 1 ∧ ¬ edge (L.selection blank) 1 a ∧ edge (L.selection fullBits) 1 a := by
    intro a ha
    rw [Finset.mem_singleton] at ha
    subst a
    refine ⟨L.nontrivial i,by simp [he,edge],Or.inl (by simpa using hv)⟩
  have repr : ∀ a ∈ ({v} : Finset Base), ∃ l : List Letter, l.length = L.N ∧
      (columns false).Isolated l ∧ disp ((columns false).s 0) l = a := by
    intro a ha
    rw [Finset.mem_singleton] at ha
    subst a
    refine ⟨(L.path i).map (slots 0),?_,isolated false _ (L.path_chain _),?_⟩
    · simp [L.path_length,Code.Levels.height,i,Blocks.row_encode]
    · rw [column_zero,displacement];rfl
  have h := (columns false).compare_many (by rw [he];exact empty_subset _) {v} fresh repr ht
  rw [Columns.series_eq _ L.selection fullBits,Columns.series_eq _ L.selection blank] at h
  simpa only [Finset.card_singleton,Nat.cast_one,one_mul] using h

theorem ordinary_domain {w t : ℝ} (hd : 100000000 ≤ d) (hw : w ∈ Window d)
    (ht : t ∈ Domain d) : 0 < t ∧ t ≤ 1/1000 ∧ 0 < w ∧ w ≤ 1/1000 := by
  have dp : 0 < d := by linarith
  have ht' : 0 < t := lt_of_lt_of_le (by positivity : 0 < 1 / (8 * √d)) ht.1
  have hup := window_small hd (show 10/√d ∈ Window d from ⟨hw.1.trans hw.2,le_rfl⟩)
  exact ⟨ht',ht.2.trans hup,window_pos dp hw,window_small hd hw⟩

theorem ordinary_inverse (n : ℕ) (hn : 100*log d ≤ (levels n).N) (hd : 100000000 ≤ d)
    (x : Bits) {w : ℝ} (hw : w ∈ Window d) :
    ∃ t ∈ Domain d, t * green (coeff n) x t = w := by
  have dp : 0 < d := by linarith
  have hup := window_small hd (show 10/√d ∈ Window d from ⟨hw.1.trans hw.2,le_rfl⟩)
  obtain ⟨t,ht⟩ := (coeff_walks n hn).solve x (l := 1/(8*√d)) (by positivity) hup
    ⟨by rw [show 2*(1/(8*√d)) = 1/(4*√d) by ring];exact hw.1,hw.2⟩
  exact ⟨t,t.property,ht⟩

theorem ordinary_response (n : ℕ) (hd : 100000000 ≤ d) (x : Bits) {w t : ℝ}
    (hw : w ∈ Window d) (ht : t ∈ Domain d) (he : t * green (coeff n) x t = w) :
    Response (sixMark ((levels n).selection x)) w (t⁻¹-w⁻¹) := by
  obtain ⟨hp,hu,_⟩ := ordinary_domain hd hw ht
  refine res_response (six_mark _) hp (by simp [Face,Color];linarith) ?_
  unfold res
  simp_rw [six_counts]
  exact he

theorem empty_cost (n : ℕ) (hd : 100000000 ≤ d) {w t : ℝ} (hw : w ∈ Window d)
    (ht : t ∈ Domain d) (he : t * green (coeff n) blank t = w) :
    t⁻¹ = w⁻¹+6*rho w := by
  obtain ⟨_,_,wp,wu⟩ := ordinary_domain hd hw ht
  have h := (ordinary_response n hd blank hw ht he).unique
    (six_free n (rho_pos w) ((rho_le wp).trans (by linarith)) (rho_eq w)) (by
      rw [show Fintype.card Face = 6 by simp [Face,Color],← one_div,lt_div_iff₀ wp]
      norm_num; linarith)
  linarith

end
end SpectralRadii.Walk
