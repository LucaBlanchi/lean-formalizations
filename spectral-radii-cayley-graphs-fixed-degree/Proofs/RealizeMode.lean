module
public import Proofs.AngleRange
public import Proofs.SymmetricSum
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}
namespace Rotor
variable {G H I : Type} [Group G] [Group H] [AddCommGroup I] {S : I → G} {n : ℕ}

theorem eventual_band :
    ∃ (R : ℕ) (u v : ℝ), 0 < R ∧ 0 < u ∧ u < v ∧
      ∀ᶠ n : ℕ in atTop, Icc ((R:ℝ)^2*height n u) (R^2*height n v) ⊆ symY (2*R^2) := by
  obtain ⟨R,a,b,hR,ha,hab,hb,hbse⟩ := transitive_interval
  obtain ⟨u,v,hu,huv,hh⟩ := boundary_window ha hab hb
  refine ⟨R,u,v,hR,hu,huv,?_⟩
  filter_upwards [hh,eventually_gt_atTop 1] with n hn pn
  let f (z : ℝ) := (R:ℝ)^2*height n z
  have hf : ContinuousOn f (Icc u v) := by
    refine continuousOn_const.mul (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
      (continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.mul (continuousOn_const.add continuousOn_id)) ?_))))
    intro z hz
    have pz : 0 < z := lt_of_lt_of_le hu hz.1
    change 2*((n:ℝ)+2+z) ≠ 0
    positivity
  intro x hx
  obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc huv.le hf hx
  obtain ⟨G,I,_,_,_,S,hr,hi,hS,ht,hb⟩ := hbse _ (hn z hz)
  have he := rotor_top pn hS ht (height_mode (hu.trans_le hz.1) n)
    (ha.trans_le (hn z hz).1) (by rwa [hi])
  rw [hi] at he
  refine ⟨_,_,_,_,shiftMark n hS,?_,shift_sym pn hS,he,shift_rf pn hS⟩
  simp [Choices,hi,sq]

end Rotor
end
end SpectralRadii.Walk
