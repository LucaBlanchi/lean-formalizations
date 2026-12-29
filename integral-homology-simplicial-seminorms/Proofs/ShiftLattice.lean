module

public import Proofs.ShiftRamp
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Torsion.Basic

@[expose] public section

namespace ZeroSeminorm.Polar

open Finset Words Encoding

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- A finite rank free group detects divisibility by evaluation on its dual. -/
theorem finite_divisor [Module.Finite ℤ A] [Module.IsTorsionFree ℤ A]
    (x : A) (m : ℤ) (h : ∀ f : A →+ ℤ, m ∣ f x) : ∃ y, x = m • y := by
  obtain ⟨n,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R:=ℤ) (M:=A)
  have hc (i : Fin n) : m ∣ b.repr x i := h (b.coord i).toAddMonoidHom
  choose z hz using hc
  refine ⟨∑ i, z i • b i,?_⟩
  rw [Finset.smul_sum]
  exact (b.sum_repr x).symm.trans (sum_congr rfl fun i _ => by rw [hz i,mul_smul])

theorem evaluation (f : A →+ B) (a : ℕ → A) (b : ℕ → B) (v : Form)
    (h : ∀ i ∈ v.1 ++ v.2, f (a i) = b i) : f (evaluate a v) = evaluate b v := by
  unfold evaluate
  rw [map_sub,map_list_sum,map_list_sum,List.map_map,List.map_map,
    List.map_congr_left (f := f ∘ a) (g := b) (l := v.1)
      (fun i hi => h i (List.mem_append.mpr (Or.inl hi))),
    List.map_congr_left (f := f ∘ a) (g := b) (l := v.2)
      (fun i hi => h i (List.mem_append.mpr (Or.inr hi)))]

theorem mod_zero (m z : ℤ) :
    QuotientAddGroup.mk' (AddSubgroup.zmultiples m) z = 0 ↔ m ∣ z := by
  change (↑z : ℤ ⧸ AddSubgroup.zmultiples m) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff,AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul,Int.cast_id]
  exact ⟨fun ⟨k,h⟩ => ⟨k,by rw [← h,mul_comm]⟩,
    fun ⟨k,h⟩ => ⟨k,by rw [h,mul_comm]⟩⟩

/-- Only the first n rows constrain the characters tested by a transfer
depending on n columns. Extend by zero off the finite set of active indices. -/
theorem finite_characters (D : Encoding.Data) (v : Form) (m : ℤ) {F : Point → ℤ}
    (hf : projected (QuotientAddGroup.mk' (AddSubgroup.zmultiples m)) D v F)
    (hr : ∀ i, 1 ≤ D.R i) {n : ℕ} (hn : remembers F D n)
    (w : State) (hw : ∀ j < n, dot D.r j w = 0)
    (s : Finset ℕ) (hs : ∀ i ∉ s, w i = 0) : m ∣ evaluate w v := by
  let d := s.sup (fun i => (w i).natAbs)
  refine (mod_zero _ _).mp (ramp hf hr hn w (d+1) (by omega) ?_ hw)
  intro i
  by_cases hi : i ∈ s
  · have H : (w i).natAbs ≤ d := le_sup (f:=fun i => (w i).natAbs) hi
    rw [abs_le];omega
  · rw [hs i hi,abs_zero];positivity

theorem divisibility [Module.IsTorsionFree ℤ A] (g : ℕ → A)
    (b : Form → ℕ → Fraction) (r : Form → ℕ → Bool)
    (hr : ∀ v t, r v t = true → evaluate g v = 0)
    (v : Form) (m : ℤ) {F : Point → ℤ}
    (hf : projected (QuotientAddGroup.mk' (AddSubgroup.zmultiples m)) (arrange b r) v F) :
    ∃ a : A, evaluate g v = m • a := by
  classical
  obtain ⟨n,hn⟩ := memory hf.1
  let s := range n ∪ (v.1 ++ v.2).toFinset
  let S := Submodule.span ℤ (g '' (s : Set ℕ))
  have : Module.Finite ℤ S := Module.Finite.iff_fg.mpr (Submodule.fg_span (s.finite_toSet.image g))
  let a (i : ℕ) : S := if hi : i ∈ s then ⟨g i,Submodule.subset_span ⟨i,hi,rfl⟩⟩ else 0
  have E (u : Form) (h : ∀ i ∈ u.1 ++ u.2, i ∈ s) :
      S.subtype (evaluate a u) = evaluate g u :=
    evaluation S.subtype.toAddMonoidHom a g u (fun i hi => by
      change (a i).val = _
      simp [a,h i hi])
  have H (f : S →+ ℤ) : m ∣ f (evaluate a v) := by
    let w : State := f ∘ a
    have hw (u : Form) : f (evaluate a u) = evaluate w u := evaluation f a w u (fun _ _ => rfl)
    rw [hw]
    refine finite_characters _ _ _ hf (fun _ => Nat.succ_pos _) hn w ?_ s ?_
    · intro j hj
      by_cases ht : r (row j) (tick j) = true
      · have P : evaluate a (row j) = 0 := by
          apply S.subtype_injective
          rw [map_zero,E _ (fun i hi => mem_union_left _ (mem_range.mpr
            (lt_of_le_of_lt (within j i hi) hj))),hr _ _ ht]
        have Q := hw (row j)
        rw [P,map_zero,← weight_eval _ j rfl] at Q
        simpa [dot,arrange,ht] using Q.symm
      · simp [dot,arrange,ht]
    · intro i hi;simp [w,a,hi]
  obtain ⟨z,hz⟩ := finite_divisor _ m H
  refine ⟨z.val,?_⟩
  rw [← E _ (fun i hi => mem_union_right _ (List.mem_toFinset.mpr hi)),hz,map_smul]
  rfl


/-- An integral transfer after reduction modulo m. For m = 0 this is
ordinary integral coboundarity. -/
def divisible (D : Encoding.Data) (v : Form) (m : ℕ) :=
  ∃ F : Point → ℤ, ContinuousOn F (space D) ∧
    ∀ x ∈ space D, (m:ℤ) ∣ F (shift 1 x) - F x - evaluate (primary x 0) v

theorem forced_modulo (g : ℕ → A) (b : Form → ℕ → Fraction) (r : Form → ℕ → Bool)
    (hr : ∀ v t, r v t = true → evaluate g v = 0) (v : Form) (m : ℕ)
    (h : divisible (arrange b r) v m) :
    ∃ a : A, ∃ k : ℤ, k ≠ 0 ∧ k • (evaluate g v - m • a) = 0 := by
  obtain ⟨F,c,hf⟩ := h
  let L := Submodule.torsion ℤ A
  let p := L.mkQ
  let f := p ∘ g
  have E (u : Form) : p (evaluate g u) = evaluate f u :=
    evaluation p.toAddMonoidHom g f u (fun _ _ => rfl)
  have he (u : Form) (t : ℕ) (ht : r u t = true) : evaluate f u = 0 := by
    rw [← E,hr u t ht,map_zero]
  have H : projected (QuotientAddGroup.mk' (AddSubgroup.zmultiples (m:ℤ))) (arrange b r) v F := by
    refine ⟨c,fun x hx => sub_eq_zero.mp ?_⟩
    rw [← map_sub,mod_zero]
    exact hf x hx
  obtain ⟨z,hz⟩ := divisibility f b r he v m H
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective L z
  have K : evaluate g v - m • a ∈ L := by
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change p _ = 0
    rw [map_sub,map_nsmul,E,hz,natCast_zsmul]
    exact sub_eq_zero.mpr (congrArg (m • ·) ha.symm)
  obtain ⟨k,hk⟩ := (Submodule.mem_torsion_iff _).mp K
  exact ⟨a,k.val,mem_nonZeroDivisors_iff_ne_zero.mp k.property,hk⟩

theorem forced (g : ℕ → A) (b : Form → ℕ → Fraction) (r : Form → ℕ → Bool)
    (hr : ∀ v t, r v t = true → evaluate g v = 0)
    (v : Form) {F : Point → ℤ} (hf : derivative (arrange b r) v F) :
    ∃ k : ℤ, k ≠ 0 ∧ k • evaluate g v = 0 := by
  have H : divisible (arrange b r) v 0 :=
    ⟨F,hf.1,fun x hx => by rw [hf.2 _ hx,sub_self];exact dvd_zero _⟩
  obtain ⟨a,k,hk,e⟩ := forced_modulo g b r hr v 0 H
  exact ⟨k,hk,by simpa using e⟩

end ZeroSeminorm.Polar
