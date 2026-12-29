module
public import Proofs.Lifts

@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Rot
open Function Classical Set

variable {I : Type}

def Assembled (s : I → Set ℝ) (p : I → U) (g : U) :=
  On (⋃ i, s i) g ∧ ∀ i, ∀ x ∈ s i, act g x = act (p i) x

theorem band_int (a b x : ℝ) : x+1 ∈ band a b ↔ x ∈ band a b := by
  constructor
  · rintro ⟨n,h1,h2⟩; refine ⟨n-1,?_⟩;push_cast;constructor <;> linarith
  · rintro ⟨n,h1,h2⟩; refine ⟨n+1,?_⟩;push_cast;constructor <;> linarith

theorem assembly {s : I → Set ℝ} (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (hs : ∀ i x, x+1 ∈ s i ↔ x ∈ s i) {p : I → U} (hp : ∀ i, On (s i) (p i)) :
    ∃ g : U, Assembled s p g := by
  let f (x : ℝ) := if h : ∃ i, x ∈ s i then act (p h.choose) x else x
  have eq (i : I) (x : ℝ) (hx : x ∈ s i) : f x = act (p i) x := by
    have H : ∃ j, x ∈ s j := ⟨i,hx⟩
    have e : H.choose = i := by
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) H.choose_spec hx
    rw [show f x = _ from dite_eq_left H,e]
  have no (x : ℝ) (hx : ¬∃ i, x ∈ s i) : f x = x := dite_eq_right hx
  have mono : StrictMono f := by
    intro x y he
    by_cases h : ∃ i, x ∈ s i
    · obtain ⟨i,hi⟩ := h
      rw [eq i x hi]
      by_cases hy : y ∈ s i
      · rw [eq i y hy];exact inc _ he
      have hl := inc (p i) he
      rw [hp i y hy] at hl
      by_cases hk : ∃ j, y ∈ s j
      · obtain ⟨j,hj⟩ := hk
        have hn : i ≠ j := by rintro rfl; contradiction
        have ha := inc (p j) hl
        rw [hp j _ (Set.disjoint_left.mp (hd hn) ((hp i).inside hi))] at ha
        rw [eq j y hj];exact ha
      · rwa [no y hk]
    · rw [no x h]
      by_cases hk : ∃ j, y ∈ s j
      · obtain ⟨j,hj⟩ := hk
        have ha := inc (p j) he
        rw [hp j x (fun e => h ⟨j,e⟩)] at ha
        rwa [eq j y hj]
      · rwa [no y hk]
  have sur : Surjective f := by
    intro x
    by_cases h : ∃ i, x ∈ s i
    · obtain ⟨i,hi⟩ := h
      exact ⟨act (p i)⁻¹ x,(eq i _ ((hp i).inv.inside hi)).trans (act_inv _ _)⟩
    exact ⟨x,no x h⟩
  have shift (x : ℝ) : f (x+1) = f x + 1 := by
    by_cases h : ∃ i, x ∈ s i
    · obtain ⟨i,hi⟩ := h
      rw [eq i _ ((hs i x).mpr hi),eq i x hi,act_one]
    rw [no x h,no _ (by simpa only [hs] using h)]
  obtain ⟨g,hg⟩ := fabricate f mono sur shift
  refine ⟨g,fun x hx => (hg x).trans (no _ (by simpa using hx)),?_⟩
  exact fun i x hx => (hg x).trans (eq i x hx)

theorem Assembled.ext {s : I → Set ℝ} {p : I → U} {g h : U} (hg : Assembled s p g)
    (hh : Assembled s p h) : g = h := by
  apply Rot.ext
  intro x
  by_cases h : x ∈ ⋃ i, s i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rw [hg.2 i x hi,hh.2 i x hi]
  · rw [hg.1 x h,hh.1 x h]

theorem Assembled.shift {s : I → Set ℝ} {p : I → U} {g : U} (hg : Assembled s p g) (f : U) :
    Assembled (fun i => act f '' s i) (fun i => f * p i * f⁻¹) (f * g * f⁻¹) := by
  constructor
  · simpa only [image_iUnion] using hg.1.conj f
  · rintro i _ ⟨x,hx,rfl⟩
    simp [hg.2 i x hx]

theorem Assembled.omitOne {s : I → Set ℝ} {p : I → U} {g : U}
    (hg : Assembled s p g) (hp : ∀ i, On (s i) (p i)) (i : I) :
    On (⋃ j : {j // j ≠ i}, s j) ((p i)⁻¹ * g) := by
  intro x hx
  by_cases h : x ∈ s i
  · rw [mul_act,hg.2 i x h,inv_act]
  have hm : x ∉ ⋃ j, s j := by
    intro e
    obtain ⟨j,hj⟩ := mem_iUnion.mp e
    by_cases hh : j = i
    · subst j;contradiction
    exact hx (mem_iUnion.mpr ⟨⟨j,hh⟩,hj⟩)
  rw [mul_act,hg.1 _ hm,(hp i).inv _ h]

end DiagonalAmalgam.Rot
end
