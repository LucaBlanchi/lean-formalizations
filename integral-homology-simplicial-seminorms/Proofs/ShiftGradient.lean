module

public import Proofs.ShiftPulse

@[expose] public section

namespace ZeroSeminorm.Polar

open Finset Filter Topology Encoding

/-- An integral transfer for the observable with coefficients v. -/
def derivative (D : Data) (v : Form) (F : Point → ℤ) := ContinuousOn F (space D) ∧
  ∀ x ∈ space D, F (shift 1 x) - F x = evaluate (primary x 0) v

variable {D : Data} {w h k : State} {v : Form} {F : Point → ℤ}

variable {B : Type} [AddCommGroup B] {e : ℤ →+ B}

def projected (e : ℤ →+ B) (D : Data) (v : Form) (F : Point → ℤ) := ContinuousOn F (space D) ∧
  ∀ x ∈ space D, e (F (shift 1 x) - F x) = e (evaluate (primary x 0) v)

theorem pulse_diff (hf : projected e D v F) (hr : ∀ i, 1 ≤ D.R i)
    (hw : ∀ i, |w i| ≤ 1) (hh : fits D h) (hk : fits D k)
    (H : ∀ j, k j - h j = dot D.r j w) :
    e (F (steady k) - F (steady h)) = e (evaluate w v) := by
  let x := pulse w h k
  have hx : x ∈ space D := pulse_mem hr hw hh hk H
  have A (a b : ℤ) (ha : a ≤ 0) (hb : 0 < b) :
      e (F (shift b x) - F (shift a x)) = e (evaluate w v) := by
    have E₁ (i : ℤ) :
        e (F (shift (i+1) x) - F (shift i x)) = if i=0 then e (evaluate w v) else 0 := by
      have u : shift (i+1) x = shift 1 (shift i x) := by
        funext t
        rw [shift,shift,shift,add_comm i 1,add_assoc]
      rw [u,hf.2 _ (shift_mem hx i)]
      by_cases hi : i=0
      · rw [show primary (shift i x) 0 = w by funext j;simp [x,primary,pulse,shift,hi],ite_eq_left hi]
      · rw [show primary (shift i x) 0 = fun _ => 0 by funext j;simp [x,primary,pulse,shift,hi],ite_eq_right hi]
        simp [evaluate]
    rw [← telescoping (fun t => F (shift t x)) (by omega : a ≤ b)]
    simp only [map_sum,E₁,sum_ite_eq',mem_Ico,ha,hb,and_self,ite_true]
  have B : Tendsto (fun j => F (shift j x)) atBot (𝓝 (F (steady h))) :=
    (hf.1 _ (steady_mem hh)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨pulse_before w h k,Eventually.of_forall (shift_mem hx)⟩)
  have C : Tendsto (fun j => F (shift j x)) atTop (𝓝 (F (steady k))) :=
    (hf.1 _ (steady_mem hk)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨pulse_after w h k,Eventually.of_forall (shift_mem hx)⟩)
  have E (a : ℤ) : ∀ᶠ b in 𝓝 a, b = a := by rw [nhds_discrete];simp
  obtain ⟨a,ha,e⟩ := ((eventually_le_atBot 0).and
    (B.eventually (E (F (steady h))))).exists
  obtain ⟨b,hb,d⟩ := ((eventually_gt_atTop 0).and
    (C.eventually (E (F (steady k))))).exists
  rw [← e,← d];exact A a b ha hb

def remembers (F : Point → ℤ) (D : Data) (n : ℕ) :=
  ∀ x ∈ space D, ∀ y ∈ space D, (∀ j < n, ∀ t, x t j = y t j) → F x = F y

/-- One step between truncated potentials. All higher coordinates can
react to the isolated pulse, without affecting either endpoint value. -/
theorem transition (hf : projected e D v F) (hr : ∀ i, 1 ≤ D.R i)
    (hw : ∀ i, |w i| ≤ 1) {n : ℕ} (hm : remembers F D n)
    (hh : fits D h) (hk : fits D k) (H : ∀ j < n, k j - h j = dot D.r j w) :
    e (F (steady k) - F (steady h)) = e (evaluate w v) := by
  let h' : State := fun j => if j < n then h j else 0
  let k' : State := fun j => if j < n then k j else dot D.r j w
  have h₀ : fits D h' := by
    intro j;unfold h';split
    · exact hh _
    · simpa using margin_nonneg D D.r j
  have k₀ : fits D k' := by
    intro j;unfold k';split
    · exact hk _
    · exact dot_small _ _ _ hw
  have E := pulse_diff hf hr hw h₀ k₀ (fun j => by
    by_cases hj : j < n
    · simp [h',k',hj,H j hj]
    · simp [h',k',hj])
  rw [hm _ (steady_mem hh) _ (steady_mem h₀) (fun j hj _ => by simp [steady,h',hj]),
      hm _ (steady_mem hk) _ (steady_mem k₀) (fun j hj _ => by simp [steady,k',hj])]
  exact E

end ZeroSeminorm.Polar
