module

public import Proofs.Single.Modulo

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Local
open Matrix Power Power.Congruence
variable {p s : ℕ} [hp : Fact p.Prime]

def sub (p s : ℕ) [Fact p.Prime] := (rises p s).range.topologicalClosure
abbrev M (p s : ℕ) [Fact p.Prime] := ↥(sub p s)
instance compact_group (p s : ℕ) [Fact p.Prime] : CompactSpace (M p s) := by
  have : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) := inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
  have : CompactSpace (Two ℤ_[p]) := SpecialLinearGroup.isClosedEmbedding_val.compactSpace
  exact isCompact_iff_compactSpace.mp (rises p s).range.isClosed_topologicalClosure.isCompact

def dense (p s : ℕ) [Fact p.Prime] : FreeGroup Bool →* M p s :=
  (rises p s).codRestrict (sub p s) (fun x =>
    subset_closure (show rises p s x ∈ (rises p s).range from ⟨x,rfl⟩))

lemma dense_inj (p : ℕ) [hp : Fact p.Prime] (hs : 2 ≤ s) :
    Function.Injective (dense p s) := by
  intro x y he
  have h : rises p s x = rises p s y := congrArg Subtype.val he
  have h' : (3:ℤ) ≤ (p:ℤ)^s := by
    have hu : 3 ≤ p^s := (show 3 ≤ p^2 by have := hp.out.two_le; nlinarith).trans
      (Nat.pow_le_pow_right hp.out.pos hs)
    exact_mod_cast hu
  apply free_cast (R:=ℤ_[p]) h'
  simpa only [rises,Int.cast_pow,Int.cast_natCast] using h

lemma along (s : ℕ) (b : Bool) (x : ℤ_[p]) : unitri b (x * (p:ℤ_[p])^s) ∈ sub p s := by
  refine DenseRange.induction_on PadicInt.denseRange_natCast x ?_ ?_
  · have hh : Continuous (fun z : ℤ_[p] => unitri b (z*(p:ℤ_[p])^s)) := by
      apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      apply continuous_matrix
      intro i j
      cases b <;> fin_cases i <;> fin_cases j <;> simp [unitri] <;> fun_prop
    exact (rises p s).range.isClosed_topologicalClosure.preimage hh
  intro n
  apply Subgroup.le_topologicalClosure
  exact ⟨(FreeGroup.of b)^n,by rw [map_pow,rises,free,FreeGroup.lift_apply_of,u_pow]⟩

lemma covers (hs : 2 ≤ s) (g : Two ℤ_[p]) (h : proj p (s+s) g = 1) : g ∈ sub p s := by
  obtain ⟨A,hA⟩ := (congruent _ _).mp h
  rw [pow_add] at hA
  let m := (p:ℤ_[p])^s
  have ha : g.val 0 0 = 1 + m*(A 0 0*m) := by
    rw [hA,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply_eq]
    unfold m; ring
  have hb : g.val 0 1 = m*(A 0 1*m) := by
    rw [hA,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply_ne (by decide),zero_add]
    unfold m; ring
  have hc : g.val 1 0 = m*(A 1 0*m) := by
    rw [hA,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply_ne (by decide),zero_add]
    unfold m; ring
  have hu : IsUnit (g.val 0 0) := by
    by_contra hn
    have H := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
    rw [ha] at H
    exact PadicInt.irreducible_p.not_dvd_isUnit isUnit_one
      ((dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : s ≠ 0)) _)).mp H)
  obtain ⟨t,ht⟩ := hu.exists_left_inv
  let v := (m*A 1 0-A 0 0)*t
  let w := (m*A 0 1-1)*t
  have H := lower_upper g m (A 0 0*m) (v*m) (w*m) ha
    (by rw [hb]; unfold w; rw [mul_right_comm _ t m,mul_assoc _ t,ht]; ring)
    (by rw [hc]; unfold v; rw [mul_right_comm _ t m,mul_assoc _ t,ht]; ring) hu.ne_zero
  rw [H]
  have h₀ : unitri true m ∈ sub p s := by simpa [m] using along s true (1:ℤ_[p])
  exact (sub p s).mul_mem ((sub p s).mul_mem
    ((sub p s).mul_mem (along s _ v) h₀) (along s _ _)) (along s _ w)

lemma open_sub (p : ℕ) [Fact p.Prime] (hs : 2 ≤ s) : IsOpen (sub p s : Set (Two ℤ_[p])) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
  exact Filter.mem_of_superset ((locally p (s+s) 1).mem_nhds rfl) (fun g hg =>
    covers hs g (Eq.trans hg (map_one _)))

end Local
end PadicBetti.Single
