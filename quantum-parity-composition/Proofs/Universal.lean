module

public import Proofs.Parity

/-! Testing universal increments with zero and one additional variable. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W A B : Type} [Fintype W] [Fintype A] [Fintype B] {q m n : ℕ} {ε : ℝ}

def Oracle.rename (P : Oracle A W) (e : A ≃ B) : Oracle B W where
  part i := P.part (e.symm i)
  adj _ := P.adj _
  idem _ := P.idem _
  disjoint _ _ h := P.disjoint _ _ (fun k => h (e.symm.injective k))

theorem Circuit.rename {U : CircuitFn A W} (h : Circuit A W q U) (e : A ≃ B) :
    Circuit B W q (fun x => U (x ∘ e)) := by
  induction h with
  | start => exact .start
  | free _ G ih => exact ih.free G
  | query _ P ih =>
    convert ih.query (P.rename e) using 1
    ext x v j
    simp only [Oracle.step,Oracle.rename,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Function.comp_apply]
    conv_rhs => rhs;rw [← e.sum_comp]
    simp

theorem flip_ampl (f : Cube A → Bool) (g : Cube B → Bool) (h : amplitude (xorFn f g) ε q) :
    amplitude (xorFn g f) ε q := by
  obtain ⟨W,hw,U,a,b,hU,ha,hb,hf⟩ := h
  refine ⟨W,hw,_,a,b,hU.rename (Equiv.sumComm A B),ha,hb,fun x => ?_⟩
  rw [xorFn,Bool.xor_comm]
  exact hf (x ∘ Equiv.sumComm A B)

theorem L_symm (f : Cube A → Bool) (g : Cube B → Bool) (ε : ℝ) :
    L (xorFn f g) ε = L (xorFn g f) ε := by
  unfold L
  congr 1
  ext q
  exact ⟨flip_ampl f g,flip_ampl g f⟩

theorem parity_cost (A : Type) [Fintype A] (hε : 0 ≤ ε) (he : ε < 1/2) :
    L (parity A) ε = Fintype.card A := by
  apply le_antisymm ((ampl_iff hε).mp ((phase_iff.mp (parity_phase A)).mono le_rfl hε))
  rw [← (parity_bounds A).1]
  exact td_lower _ hε he

theorem constant_cost (g : Cube B → Bool) (d : ℕ) :
    (∀ ε : ℝ, 0 ≤ ε → ε < 1/2 → L g ε = d) ↔ td g = d ∧ L₀ g = d := by
  constructor
  · intro h
    obtain ⟨ε,hε,he,e⟩ := td_attained g
    exact ⟨e.symm.trans (h ε hε he),(L_zero g).symm.trans (h 0 le_rfl (by norm_num))⟩
  rintro ⟨ht,hg⟩ ε hε he
  have hh := td_lower g hε he
  have hu := (ampl_iff hε).mp ((phase_iff.mp (exact_L g)).mono le_rfl hε)
  omega

theorem universal_L (g : Cube B → Bool) (d : ℕ) :
    (∀ (A : Type) [Fintype A] (f : Cube A → Bool) (ε : ℝ), 0 ≤ ε → ε < 1/2 →
      L (xorFn f g) ε = L f ε + d) ↔ td g = d ∧ L₀ g = d := by
  constructor
  · intro h
    apply (constant_cost g d).mp
    intro ε hε he
    have hu := h Empty (parity Empty) ε hε he
    rw [L_symm,parity_add g Empty hε he,parity_cost Empty hε he] at hu
    omega
  rintro ⟨ht,hg⟩ A _ f ε hε he
  obtain ⟨h,k⟩ := xor_bounds f g hε he
  omega

theorem universal_Q (g : Cube B → Bool) (m : ℕ) :
    (∀ (A : Type) [Fintype A] (f : Cube A → Bool) (ε : ℝ), 0 ≤ ε → ε < 1/2 →
      Q (xorFn f g) ε = Q f ε + m) ↔ td g = 2*m ∧ L₀ g = 2*m := by
  constructor
  · intro h
    apply (constant_cost g _).mp
    intro ε hε he
    have hu (A : Type) [Fintype A] :
        (L g ε + Fintype.card A + 1)/2 = (Fintype.card A + 1)/2 + m := by
      have hh := h A (parity A) ε hε he
      rw [Q_half _ hε,Q_half _ hε,L_symm,parity_add g A hε he,parity_cost A hε he] at hh
      exact hh
    have h₀ := hu Empty
    have h₁ := hu Unit
    simp only [Fintype.card_empty] at h₀
    simp only [Fintype.card_unit] at h₁
    omega
  intro h A _ f ε hε he
  rw [Q_half _ hε,Q_half _ hε,(universal_L g _).mpr h A f ε hε he]
  omega

end ParityComposition
