module

public import Proofs.DirectionsOrbit
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace ZeroSeminorm.Diagonal.Amalgam

open scoped Classical
noncomputable section

variable {G : Type} [Group G] {P : Bool → Subgroup G} {x y u v r a b k : G} {n : ℕ}

theorem constant_right (hp : FreePair P) (hx : x ∉ P false) (hy : y ∈ P false) :
    sel P (x*y) = sel P x := by
  obtain ⟨u,v,r,h⟩ := hp.far hx
  have ht : Trail P false (r*y) := by
    rcases h.tail with hh|hh
    · have h' := (P false).mul_mem hh.1 hy
      by_cases ha : r*y ∈ mid P
      · exact .inl ha
      · exact .inr (.one h' ha)
    · by_cases hm : y ∈ mid P
      · exact .inr (hh.right hm)
      cases hh with
      | one hr =>
        by_cases ha : r*y ∈ mid P
        · exact .inl ha
        · exact .inr (.one ((P false).mul_mem hr hy) ha)
      | @more _ c s hc hn hs =>
        -- Appending a centre syllable may reduce the final syllable;
        -- use disjointness in the reverse direction instead.
        rcases hp.split (c*s*y) with ht|ht
        · exact ht
        have hyy := (P false).inv_mem hy
        have hnn := mt (mid P).inv_mem_iff.mp hm
        have hz : Start P true (c*s) := by
          have h' : ∀ {i z}, Start P i z → z*y⁻¹ ∈ mid P ∨ Start P i (z*y⁻¹) ∨
              (i=false ∧ z ∈ P false) := by
            intro i z h
            induction h with
            | @one i z hz hn =>
              cases i
              · exact .inr (.inr ⟨rfl,hz⟩)
              · exact .inr (.inl (.more hz hn (.one hyy hnn)))
            | @more i z t hz hn ht ih =>
              rw [mul_assoc]
              rcases ih with ha|ha|⟨he,_⟩
              · exact .inr (.inl ((Start.one hz hn).right ha))
              · exact .inr (.inl (.more hz hn ha))
              · cases i
                · contradiction
                exact .inr (.inl (head hz hn (by
                  have ht' := (P false).mul_mem ‹t ∈ P false› hyy
                  by_cases h : t*y⁻¹ ∈ mid P
                  · exact .inl h
                  · exact .inr (.one ht' h))))
          rcases h' ht with ha|ha|⟨he,_⟩
          · exact (hp.nontrivial (Start.more hc hn hs) (by simpa using ha)).elim
          · simpa using ha
          · contradiction
        exact (hp.opposite hz (.more hc hn hs)).elim
  have h' : Far P (x*y) u v (r*y) := ⟨h.center,h.leaf,h.remote,ht,by rw [h.factor,mul_assoc]⟩
  rw [h'.sel_eq hp,h.sel_eq hp]

def sep (P : Bool → Subgroup G) (t : Fin n → G) : Prop :=
  Function.Injective (fun i => sel P (t i))

def visible (P : Bool → Subgroup G) (t : Fin n → G) : Prop :=
  sep P t ∧ ∀ a ∈ P false, ∃ i y, y ∈ sel P (t i) ∧ a⁻¹*y ∉ mid P

def strong (P : Bool → Subgroup G) (t : Fin n → G) : Prop :=
  sep P t ∧ ∀ a ∈ P false, ∀ k, ∃ i, i ≠ k ∧ ∃ y, y ∈ sel P (t i) ∧ a⁻¹*y ∉ mid P

def dir (P : Bool → Subgroup G) (x : G) : G ⧸ P false :=
  if h : ∃ a b t, Far P x a b t then
    ↑(h.choose * h.choose_spec.choose)
  else ↑(1:G)

theorem Far.dir_eq (hx : Far P x u v r) (hp : FreePair P) : dir P x = ↑(u*v) := by
  have h : ∃ a b t, Far P x a b t := ⟨u,v,r,hx⟩
  rw [dir,dite_eq_left h,eq_comm,QuotientGroup.eq,mul_inv_rev,← mul_assoc, mul_assoc v⁻¹ u⁻¹]
  exact ((hx.unique h.choose_spec.choose_spec.choose_spec hp).2).1

def shift (x : G) (t : Fin n → G) : Fin n → G := fun i => x⁻¹ * t i

theorem Far.both (hx : Far P x u v r) (hp : FreePair P) {t : Fin n → G}
    (hn : 3 ≤ n) (h₁ : sep P t) (h₂ : sep P (shift x t)) :
    r ∈ P false ∧ (∃ k, ∀ i, i ≠ k →
      ∀ y ∈ sel P (shift x t i), r*y ∈ mid P) ∧
    ∀ i, dir P (t i) ≠ ↑x → ∀ y ∈ sel P (shift x t i), r*y ∈ mid P := by
  let S := fun i => Trail P false ((u*v)⁻¹*t i)
  have he (i) (hi : S i) : Far P (t i) u v ((u*v)⁻¹*t i) :=
    ⟨hx.center,hx.leaf,hx.remote,hi,(mul_inv_cancel_left _ _).symm⟩
  have hle (i j) (hi : S i) (hj : S j) : i=j :=
    h₁ (((he i hi).sel_eq hp).trans ((he j hj).sel_eq hp).symm)
  obtain ⟨k,hk⟩ : ∃ k, ∀ i, i ≠ k → Start P true ((u*v)⁻¹*t i) := by
    obtain ⟨k,hk⟩ : ∃ k, ∀ i, S i → i=k := by
      by_cases h : ∃ k, S k
      · obtain ⟨k,hk⟩ := h
        exact ⟨k,fun i hi => hle i k hi hk⟩
      · exact ⟨⟨0,by omega⟩,fun i hi => (h ⟨i,hi⟩).elim⟩
    exact ⟨k,fun i hi => (hp.split _).resolve_left (fun h => hi (hk i h))⟩
  have hf (i) : shift x t i = r⁻¹ * ((u*v)⁻¹*t i) := by rw [shift,hx.factor,mul_inv_rev,mul_assoc]
  have hr : r ∈ P false := by
    by_contra hr
    rcases hx.tail with h|h
    · exact hr h.1
    obtain ⟨a,b,hab⟩ := h.back hr
    have hg (i) (hi : i ≠ k) : sel P (shift x t i) = (fun m => a*m) '' orbitSel P b := by
      obtain ⟨s,hs⟩ := hab _ (.inr (hk i hi))
      rw [hf,hs.sel_eq hp]
    have huv (i j) (hi : i ≠ k) (hj : j ≠ k) : i=j := h₂ ((hg i hi).trans (hg j hj).symm)
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    let l : Fin n := ⟨2,by omega⟩
    have h₀ : i ≠ j := by simp [i,j]
    have h₁ : i ≠ l := by simp [i,l]
    have h₂ : j ≠ l := by simp [j,l]
    by_cases h : i=k
    · exact h₂ (huv j l (h ▸ Ne.symm h₀) (h ▸ Ne.symm h₁))
    by_cases h' : j=k
    · exact h₁ (huv i l h (h' ▸ Ne.symm h₂))
    exact h₀ (huv i j h h')
  have hh (i) (hz : Start P true ((u*v)⁻¹*t i)) (y) (hy : y ∈ sel P (shift x t i)) : r*y ∈ mid P := by
    have h := sel_left hr hy
    rw [hf,mul_inv_cancel_left] at h
    obtain ⟨b,s,hb,hb',hs,he⟩ := hz.first
    have hv : Far P ((u*v)⁻¹*t i) 1 b s := ⟨(P false).one_mem,hb,hb',hs,by rwa [one_mul]⟩
    rw [hv.sel_eq hp] at h
    obtain ⟨m,hm,hm'⟩ := h
    simp only [one_mul] at hm'
    exact hm' ▸ hm.1
  refine ⟨hr,⟨k,fun i hi => hh i (hk i hi)⟩,fun i hi => hh i ((hp.split _).resolve_left ?_)⟩
  intro h
  apply hi
  rw [(he i h).dir_eq hp,QuotientGroup.eq,hx.factor,inv_mul_cancel_left]
  exact hr

theorem not_strong (hp : FreePair P) (hx : x ∉ P false) {t : Fin n → G}
    (hn : 3 ≤ n) (h₁ : sep P t) (h₂ : strong P (shift x t)) : False := by
  obtain ⟨u,v,r,h⟩ := hp.far hx
  obtain ⟨hr,⟨k,hk⟩,_⟩ := h.both hp hn h₁ h₂.1
  obtain ⟨i,hi,y,hy,hy'⟩ := h₂.2 r⁻¹ ((P false).inv_mem hr) k
  rw [inv_inv] at hy'
  exact hy' (hk i hi y hy)

theorem direction (hp : FreePair P) (hx : x ∉ P false) {t : Fin n → G}
    (hn : 3 ≤ n) (h₁ : sep P t) (h₂ : visible P (shift x t)) :
    ∃ i, dir P (t i) = ↑x := by
  obtain ⟨u,v,r,h⟩ := hp.far hx
  obtain ⟨hr,_,h'⟩ := h.both hp hn h₁ h₂.1
  obtain ⟨i,y,hy,hy'⟩ := h₂.2 r⁻¹ ((P false).inv_mem hr)
  rw [inv_inv] at hy'
  exact ⟨i,by_contra (fun he => hy' (h' i he y hy))⟩

end
end ZeroSeminorm.Diagonal.Amalgam
