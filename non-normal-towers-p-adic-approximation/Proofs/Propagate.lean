module

public import Proofs.Cells

@[expose] public noncomputable section

namespace NonNormalTower.Mapping.Solves

variable {p A : ℕ} [hp : Fact p.Prime] {Y M : Type} [AddCommGroup M]
variable {α : Motion (Bg A) Y} {f : Y → M}
variable (h : Solves α f) (ho : HasPOrders p α) (hc : Nat.Coprime p A)
include h ho hc

lemma horizontal_const (y : Y) : f (α (x A) y) = f y := by
  obtain ⟨k,hk⟩ := ho (x A)
  let U := ZMod.unitOfCoprime A (hc.symm.pow_right k)
  let m := (U⁻¹.val).val
  have he : A*m ≡ 1 [MOD p^k] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_one]
    change (A : ZMod (p^k)) * ((U⁻¹.val).val : ZMod (p^k)) = 1
    rw [ZMod.natCast_zmod_val]
    exact Units.mul_inv U
  have hfix (l : ℕ) : f (α ((x A^A)^l) y) = f y := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ',map_mul,Equiv.Perm.mul_apply,h.vertical,ih]
  have hv := hfix m
  rw [← pow_mul,map_pow,pow_eq_pow_of_modEq he hk,pow_one] at hv
  exact hv

lemma horizontal_inv (j : ℕ) (y : Y) : f (α ((x A)⁻¹ ^ j) y) = f y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',map_mul,Equiv.Perm.mul_apply,← h.horizontal_const ho hc (α ((x A)⁻¹) _)]
    simpa using ih

lemma forward (y : Y) : f (α (t A) y) = A • f y := by
  rw [h.horizontal]
  simp only [h.horizontal_inv ho hc,Finset.sum_const,Finset.card_range]

lemma iterates (r : ℕ) (y : Y) : f (α (t A^r) y) = A^r • f y := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply, h.forward ho hc, ih,pow_succ',mul_smul]

lemma fractions (g : Bg A) :
    ∃ a b : ℕ, ht (stable A) g = (a:ℤ)-b ∧
      ∀ y, A^b • f (α g y) = A^a • f y := by
  let H : Subgroup (Bg A) :=
    { carrier := {g | ∃ a b : ℕ, ht (stable A) g = (a:ℤ)-b ∧
          ∀ y, A^b • f (α g y) = A^a • f y}
      one_mem' := ⟨0,0,by simp [ht],by simp⟩
      inv_mem' := by
        rintro a ⟨u,v,he,hf⟩
        exact ⟨v,u,by rw [ht_inv,he]; ring,fun y => by simpa using (hf (α a⁻¹ y)).symm⟩
      mul_mem' := by
        rintro a b ⟨u,v,he,hf⟩ ⟨j,k,he',hf'⟩
        refine ⟨u+j,v+k,by rw [ht_mul,he,he',Nat.cast_add,Nat.cast_add]; ring,?_⟩
        intro y
        rw [map_mul,Equiv.Perm.mul_apply,pow_add,pow_add,mul_comm (A^v),mul_smul,hf,
          smul_comm,hf',mul_smul] }
  apply PresentedGroup.generated_by (rels A) H _ g
  rintro (_|_)
  · exact ⟨0,0,by simpa [x] using ht_x A,fun y => by simpa [x] using h.horizontal_const ho hc y⟩
  · exact ⟨1,0,by simpa [t] using ht_t A,fun y => by simpa [t] using h.forward ho hc y⟩

lemma push (g : Bg A) (y : Y) (m : ℕ) (hg : ht (stable A) g = m) :
    f (α g y) = A^m • f y := by
  obtain ⟨a,b,he,hf⟩ := h.fractions ho hc g
  have ha : a = b+m := by omega
  -- Cancel the first factor on both sides by using the common period of t.
  obtain ⟨k,hk⟩ := ho (t A)
  have hfix (v : Y) : A^(p^k*b) • f v = f v := by
    rw [← h.iterates ho hc,map_pow,pow_mul,hk,one_pow]; rfl
  have hl : b ≤ p^k*b := Nat.le_mul_of_pos_left b (pow_pos hp.out.pos k)
  have hh := congrArg (fun z : M => A^(p^k*b-b) • z) (hf y)
  rw [ha,pow_add _ b m,mul_smul (A^b),← mul_smul,←mul_smul,← pow_add,
      Nat.sub_add_cancel hl,hfix,smul_comm,hfix] at hh
  exact hh

lemma period_value (u : Orbits α) : A^period p α u • f u.out = f u.out := by
  obtain ⟨g,hg,hg'⟩ := (loop_heights ho u).1
  exact (h.push ho hc g u.out _ hg').symm.trans (congrArg f hg)

lemma normalized (y : Y) : f y = A^coord p α y • f (cls α y).out := by
  obtain ⟨g,hg,hg'⟩ := short_path ho y
  exact (congrArg f hg).symm.trans (h.push ho hc _ _ _ hg')

end NonNormalTower.Mapping.Solves
