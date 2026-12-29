module

public import Proofs.Residual

@[expose] public section

namespace DenseSpectrum

open Set FreeGroup

noncomputable section

abbrev Y := FreeGroup Z ⧸ reflected
def centerPoint : Y := ↑(1:FreeGroup Z)

theorem center_fixed {w : FreeGroup Z} : w • centerPoint = centerPoint ↔ w ∈ reflected := by
  change (↑(w*1) : Y) = ↑(1:FreeGroup Z) ↔ _
  rw [eq_comm,QuotientGroup.eq,inv_one,one_mul,mul_one]

theorem paired_fixed {S : Type} (q : Z → Equiv.Perm S) (y : S)
    (h : ∀ i, q i ((q i⁻¹)⁻¹ y) = y)
    (w : FreeGroup Z) (hw : w ∈ reflected) : lift q w y = y := by
  change Pairs mirrors w.toWord at hw
  rw [← mk_toWord (x := w)]
  generalize w.toWord = l at *
  induction hw with
  | nil => exact congrArg (fun σ : Equiv.Perm S => σ y) (_root_.map_one (lift q))
  | @cons i j l hij _ ih =>
    rw [show FreeGroup.mk ((i,true)::(j,false)::l) = pair i j * FreeGroup.mk l from rfl,
      _root_.map_mul,Equiv.Perm.mul_apply,ih]
    rcases hij with rfl|rfl
    · simp [pair]
    · simpa [pair] using h j⁻¹

/-- A finite permutation model distinguishing a nonedge word that is periodic
in the letter index. The antipodal pair constraints survive periodization. -/
theorem periodic_edge (w : FreeGroup Z) (hw : w ∉ reflected) :
    ∃ (L : Type) (_ : Group L) (_ : Finite L) (p : Z →* L)
      (K : Type) (_ : Group K) (_ : Finite K) (q : Z → K),
      (∀ g, p g = 1 → ∀ x, q (g • x) = q x) ∧
      ∀ a ∈ reflected, lift q w ≠ lift q a := by
  obtain ⟨U,T,hU,hT,hx,_,hw'⟩ := patch w centerPoint
  let R := T ∪ Inv.inv '' T
  have hr : R.Finite := hT.union (hT.image _)
  have hi {x : Z} (h : x ∈ R) : x⁻¹ ∈ R := by
    rcases h with h | ⟨i,hi,rfl⟩
    · exact .inr ⟨x,h,rfl⟩
    · exact .inl (by simpa using hi)
  let V := U ∪ (fun i => (of i)⁻¹ • centerPoint) '' R
  have hv : V.Finite := hU.union (hr.image _)
  have := hv.to_subtype
  let y : V := ⟨centerPoint,.inl hx⟩
  obtain ⟨b,hb⟩ := local_perms (α := Z) hv
  have hbg (i) (hi' : i ∈ R) : b i ((b i⁻¹)⁻¹ y) = y := by
    have hz : (of i⁻¹)⁻¹ • centerPoint ∈ V := .inr ⟨_,hi hi',rfl⟩
    let z : V := ⟨_,hz⟩
    have h₀ : b i⁻¹ z = y := by
      apply Subtype.ext
      rw [hb R _ (hi hi')]
      · simp [z,y]
      · simp [z];exact y.property
    have h₁ : of i • z.val = centerPoint := by
      rw [show z.val = (of i⁻¹)⁻¹ • centerPoint from rfl,← mul_smul]
      exact center_fixed.mpr (pair_mem (R := mirrors) (x := i) (y := i⁻¹) mirrors_symm mirrors_trans (.inr (inv_inv _).symm))
    rw [← h₀]
    change b i ((b i⁻¹).symm (b i⁻¹ z)) = b i⁻¹ z
    rw [Equiv.symm_apply_apply,h₀]
    exact Subtype.ext ((hb R i hi' z (h₁.symm ▸ y.property)).trans h₁)
  have := cyclic_rf
  obtain ⟨L,lg,lf,p,q,hq,he,hn⟩ := extend_orbit hr (separates_regular Z) b
  have hq' (i : Z) : q i ((q i⁻¹)⁻¹ y) = y := by
    by_cases h : ∃ x ∈ R, ∃ g, p g = 1 ∧ g • x = i
    · obtain ⟨x,hx,g,hg,rfl⟩ := h
      rw [hq g hg,smul_eq_mul,mul_inv,← smul_eq_mul,hq g⁻¹ (by simp [hg]),
        he x hx,he _ (hi hx)]
      exact hbg x hx
    · push Not at h
      have hh : q i⁻¹ = 1 := by
        apply hn
        intro x hx g hg e
        apply h _ (hi hx) g⁻¹ (by simp [hg])
        rw [smul_eq_mul,← mul_inv,← smul_eq_mul,e, inv_inv]
      simp [hn i h,hh]
  refine ⟨L,lg,lf,p,Equiv.Perm V,inferInstance,inferInstance,q,hq,?_⟩
  intro a ha e
  have hm : Matches V T q := by
    intro i hi'
    rw [he i (.inl hi')]
    exact hb T _ hi'
  have ee : (lift q w y).val = w • centerPoint := hw' V subset_union_left q hm _
  rw [e,paired_fixed q y hq' a ha] at ee
  exact hw (center_fixed.mp ee.symm)

end
end DenseSpectrum
