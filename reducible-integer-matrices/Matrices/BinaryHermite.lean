module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Module

@[expose] public section


namespace Matrices
open Submodule
variable {E : Type*} [AddCommGroup E]

private theorem positive_period (L : Submodule ℤ E) (u : E)
    {t : ℤ} (ht : t ≠ 0) (h : t • u ∈ L) :
    ∃ a : ℕ, 0 < a ∧ ∀ z : ℤ, z • u ∈ L ↔ (a:ℤ) ∣ z := by
  let I : Ideal ℤ := L.comap (LinearMap.toSpanSingleton ℤ E u)
  let g := Submodule.IsPrincipal.generator I
  have he (z : ℤ) : z • u ∈ L ↔ g ∣ z := Submodule.IsPrincipal.mem_iff_generator_dvd I
  have hg : g ≠ 0 := by
    intro hz
    exact ht (zero_dvd_iff.mp (hz ▸ (he _).mp h))
  refine ⟨g.natAbs,Int.natAbs_pos.mpr hg,?_⟩
  intro z
  rw [he,Int.natCast_natAbs,abs_dvd]

def hermiteLattice (u v : E) (a b : ℕ) (c : Fin a) : Submodule ℤ E :=
  span ℤ ({(a:ℤ) • u, (c.val:ℤ) • u + (b:ℤ) • v} : Set E)

theorem hermite_exists (L : Submodule ℤ E) (u v : E)
    (hs : L ≤ span ℤ ({u,v} : Set E)) {t : ℤ} (ht : t ≠ 0)
    (hu : t • u ∈ L) (hv : t • v ∈ L) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∃ c : Fin a, L = hermiteLattice u v a b c := by
  obtain ⟨a,ha,ha'⟩ := positive_period L u ht hu
  obtain ⟨b,hb,hb'⟩ := positive_period (L ⊔ ℤ ∙ u) v ht
    (show t • v ∈ L ⊔ ℤ ∙ u from (show L ≤ L ⊔ ℤ ∙ u from le_sup_left) hv)
  have hau := (ha' a).mpr dvd_rfl
  obtain ⟨x,hx,y,hy,he⟩ := mem_sup.mp ((hb' b).mpr dvd_rfl)
  obtain ⟨k,rfl⟩ := mem_span_singleton.mp hy
  let c : Fin a := ⟨((-k) % (a:ℤ)).toNat,by
    have h₁ := Int.emod_nonneg (-k) (show (a:ℤ) ≠ 0 by omega)
    have h₂ := Int.emod_lt_of_pos (-k) (show (0:ℤ) < a by omega)
    omega⟩
  have hc : (c.val:ℤ) = -k - a * ((-k)/(a:ℤ)) := by
    change ((((-k) % (a:ℤ)).toNat:ℤ)) = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.emod_def]
  have hcv : (c.val:ℤ) • u + (b:ℤ) • v ∈ L := by
    have hh := L.sub_mem hx (L.smul_mem ((-k)/(a:ℤ)) hau)
    rw [hc,← he]
    convert hh using 1
    module
  refine ⟨a,b,ha,hb,c,le_antisymm ?_ (span_le.mpr ?_)⟩
  · intro z hz
    obtain ⟨i,j,rfl⟩ := mem_span_pair.mp (hs hz)
    have hj : j • v ∈ L ⊔ ℤ ∙ u := by
      exact mem_sup.mpr ⟨_,hz,-i • u,smul_mem _ _ (mem_span_singleton_self _),by module⟩
    obtain ⟨d,rfl⟩ := (hb' j).mp hj
    have hm : (i - d*(c.val:ℤ)) • u ∈ L := by
      convert L.sub_mem hz (L.smul_mem d hcv) using 1
      module
    obtain ⟨e,he⟩ := (ha' _).mp hm
    apply mem_span_pair.mpr
    refine ⟨e,d,?_⟩
    have hi : i = a * e + d * (c.val:ℤ) := (sub_eq_iff_eq_add.mp he)
    conv_rhs => rw [hi]
    module
  · intro z hz
    rcases hz with rfl|hz
    · exact hau
    · exact (show z = _ from hz).symm ▸ hcv

end Matrices
