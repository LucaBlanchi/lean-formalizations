module
public import Proofs.Shift.Residual

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

variable (f : Colour) (n : ℕ)

theorem cyclic {u : Bits} (hu : Rich u) (hf : Tail f u) :
    Nonempty (derivedSeries (J f n) 2 ≃* Multiplicative (ZMod n)) := by
  have H (x : derivedSeries (J f n) 2) : ∃ w ∈ D₂, qmap f n w = x.val := by
    exact (show derivedSeries (J f n) 2 ≤ D₂.map (qmap f n) from
      (map_derivedSeries_eq (surj f n) 2).ge) x.property
  choose L hL he using H
  let c (x : derivedSeries (J f n) 2) := Multiplicative.ofAdd (count f (L x) : ZMod n)
  have hc (x y) : c (x*y) = c x * c y := by
    have h := (self_eq f n (hL (x*y)) (D₂.mul_mem (hL x) (hL y))).mp
      (by rw [map_mul,he,he,he]; rfl)
    rw [count_mul _ (hL x) (hL y),Int.cast_add] at h
    exact congrArg Multiplicative.ofAdd h
  let m := MonoidHom.mk' c hc
  refine ⟨MulEquiv.ofBijective m ⟨?_,?_⟩⟩
  · intro x y heq
    apply Subtype.ext
    rw [← he,← he y,self_eq f n (hL x) (hL y)]
    exact congrArg Multiplicative.toAdd heq
  intro t
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective t.toAdd
  obtain ⟨v,hv,_⟩ := forces hu hf (by decide : 0 < 1) 0 ∅
  rw [one_smul,add_zero] at hv
  let w := test (pick v)^(z*sign f v)
  have hw : w ∈ D₂ := D₂.zpow_mem (test_mem _) _
  have hn : qmap f n w ∈ derivedSeries (J f n) 2 := by
    rw [← map_derivedSeries_eq (surj f n)]
    exact ⟨_,hw,rfl⟩
  let x := (⟨_,hn⟩ : derivedSeries (J f n) 2)
  have hh := (self_eq f n (hL x) hw).mp (he x)
  have hd : count f w = z := by
    unfold w
    rw [count_pow f (test_mem _),count_test,picked]
    rcases hv with a|a <;> simp [a]
  rw [hd,hz] at hh
  exact ⟨x,congrArg Multiplicative.ofAdd hh⟩

theorem standard_quotient : ∃ t : J f n →* FreeMet, t.ker = derivedSeries (J f n) 2 ∧
    ∀ x, t (qmap f n x) = dmap x := by
  let t := QuotientGroup.lift (K f n) dmap (fun x hx => (QuotientGroup.eq_one_iff _).mpr hx.1)
  refine ⟨t,?_,fun _ => rfl⟩
  rw [← map_derivedSeries_eq (surj f n)]
  apply le_antisymm
  · intro y hy
    obtain ⟨x,rfl⟩ := surj f n y
    exact ⟨x,(QuotientGroup.eq_one_iff _).mp hy,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (QuotientGroup.eq_one_iff _).mpr hx

theorem above : ∃ t : (P ⧸ shared) →* J f n, t.ker ≤ Subgroup.center (P ⧸ shared) ∧
    ∀ x, t (QuotientGroup.mk' shared x) = qmap f n x := by
  let t := QuotientGroup.lift shared (qmap f n)
    (fun x hx => (QuotientGroup.eq_one_iff _).mpr (erased f n hx))
  refine ⟨t,?_,fun _ => rfl⟩
  intro y hy
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective shared y
  have hx : qmap f n x = 1 := hy
  apply common_central
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective shared)]
  exact ⟨x,((killed f n).mp hx).1,rfl⟩

end FiniteResidual.Shift
