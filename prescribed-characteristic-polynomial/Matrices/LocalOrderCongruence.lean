module

public import Matrices.LocalOrderExpand
public import Matrices.LocalOrderSamples

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset

variable {a d m q r : ℕ} {O : Type} [CommRing O]

theorem det_mod_eq (c : Basis (Fin d) ℤ (Fin a → O))
    (x y : Fin a → Fin a → O) (hr : r ∣ q)
    (h : ∃ z,x-y = q • z) :
    ((LinearMap.det (columns x) : ℤ) : ZMod r) = ((LinearMap.det (columns y) : ℤ) : ZMod r) := by
  obtain ⟨z,hz⟩ := h
  have he : columns x - columns y = (q:ℤ) • columns z := by
    apply LinearMap.ext
    intro w
    change (∑ i,w i • x i) - (∑ i,w i • y i) = (q:ℤ) • ∑ i,w i • z i
    rw [← sum_sub_distrib,Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_sub,show x i - y i = q • z i from congrFun hz i,natCast_zsmul]
    exact smul_comm _ _ _
  let f := (Int.castRingHom (ZMod r)).mapMatrix (m := Fin d)
  have he' : f (LinearMap.toMatrix c c (columns x)) = f (LinearMap.toMatrix c c (columns y)) := by
    rw [← sub_eq_zero,← map_sub,← map_sub,he,map_smul,natCast_zsmul,map_nsmul]
    have hq : (q : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff q r).mpr hr
    rw [← Nat.cast_smul_eq_nsmul (ZMod r),hq,zero_smul]
  rw [← LinearMap.det_toMatrix c,← LinearMap.det_toMatrix c (columns y)]
  exact ((Int.castRingHom (ZMod r)).map_det _).trans
    ((congrArg Matrix.det he').trans ((Int.castRingHom (ZMod r)).map_det _).symm)

theorem det_rep (c : Basis (Fin d) ℤ (Fin a → O))
    (x : Fin a → Fin a → O) (hr : r ∣ q) :
    (¬ (r:ℤ) ∣ LinearMap.det (columns (Quotient.out (x : Samples (Fin a → O) a q)))) ↔
      ¬ (r:ℤ) ∣ LinearMap.det (columns x) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    det_mod_eq c _ x hr (sample_difference x q)]

theorem expand_add (b : Fin d → Fin a → O) (e : Fin m ≃ Fin a × Fin d)
    (x y : Fin m → ℤ) : expand b e (x+y) = expand b e x + expand b e y := by
  ext i
  simp [expand,add_smul,sum_add_distrib]

theorem expand_mem {H : Submodule ℤ (Fin a → O)} (b : Basis (Fin d) ℤ H)
    (e : Fin m ≃ Fin a × Fin d) (x : Fin m → ℤ) (i : Fin a) :
    expand (fun j => (b j).val) e x i ∈ H :=
  H.sum_mem (fun j _ => H.smul_mem _ (b j).property)

theorem expand_surj {H : Submodule ℤ (Fin a → O)} (b : Basis (Fin d) ℤ H)
    (e : Fin m ≃ Fin a × Fin d) (g : Fin a → Fin a → O) (hg : ∀ i,g i ∈ H) :
    ∃ x : Fin m → ℤ,expand (fun j => (b j).val) e x = g := by
  let y (i) : H := ⟨g i,hg i⟩
  refine ⟨fun i => b.repr (y (e i).1) (e i).2,?_⟩
  funext i
  have he := congrArg Subtype.val (b.sum_repr (y i))
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at he
  simpa only [expand,e.apply_symm_apply] using he

end
end Matrices.LocalOrder
