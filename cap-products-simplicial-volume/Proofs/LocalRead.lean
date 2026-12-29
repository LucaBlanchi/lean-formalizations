module

public import Proofs.LocalPair
public import Proofs.Class

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

namespace Transport
variable (S : Transport X R t)

theorem cls_sub (A : X.Subcomplex) {x : X _⦋q⦌} (hx : x ∈ A.obj _) (v : Fin t → R) :
    S.cls A x v = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, hx, v, rfl⟩)

theorem cls_closed (A : X.Subcomplex) (x : X _⦋q+1⦌) (v : Fin t → R) :
    S.dualDiff (S.cls A) x v = 0 := by
  have h : (S.rel A q).mkQ (S.edge x v) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_sup_right (LinearMap.mem_range.mpr ⟨Finsupp.single x v, ?_⟩))
    exact Finsupp.lsum_single R _ _ _
  simp only [edge, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul] at h
  simp only [dualDiff, LinearMap.sum_apply, LinearMap.smul_apply]
  exact h

theorem pair_sub (A : X.Subcomplex) (a : X _⦋d⦌ → Fin t → R)
    {x : X _⦋n⦌} (hx : x ∈ A.obj _) :
    S.pair a (S.cls (q := q) A) x = 0 :=
  S.cls_sub A (A.map (segment q n (n-q)).op hx) _

theorem pair_closed (a : (S.diff d).ker) (A : X.Subcomplex)
    (x : X _⦋n+1⦌) (h : d+q=n) :
    (∑ i ∈ range (n+2), (-1:R)^i • S.pair a.val (S.cls (q := q) A) (face i x)) = 0 := by
  rw [S.leibniz _ _ x h, LinearMap.mem_ker.mp a.property]
  simp [pair, S.cls_closed]

theorem read_eval (A : X.Subcomplex) (c : Chains R X m) (q : ℕ) (a : (S.diff d).ker) :
    S.read A c q (S.eval c d a) =
      ∑ j : c.support, c j • S.pair a.val (S.cls (q := q) A) j.val := by
  change (∑ j : c.support, S.cls A (back q j.val)
    (S.go j.val 0 (m-q) (c j • a.val (front d j.val)))) = _
  simp only [pair, map_smul]

theorem lower_zero (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (d e : ℕ) (hde : d < e) (hem : e ≤ m) (hp : d % 2 = e % 2)
    (a : (S.diff d).ker) : S.read A c (m-e) (S.eval c d a) = 0 := by
  cases m with
  | zero => omega
  | succ n =>
    let q := n+1-e
    let b := S.cls (q := q) A
    have hg : ∀ x ∈ A.obj _, S.pair (n := n) a.val b x = 0 :=
      fun _ hx => S.pair_sub A a.val hx
    have h := cycle_test A c hc _ hg
    let k := (e-d-2)/2
    have hk : n+1 = d + (2*k+2) + q := by unfold k q; omega
    have hb : ∀ x v, S.dualDiff b x v = 0 := S.cls_closed _
    simp only [S.cancel a.val b (LinearMap.mem_ker.mp a.property) hb _ k hk] at h
    apply (IsUnit.smul_eq_zero (IsUnit.pow d (IsUnit.neg (isUnit_one (M := R))))).mp
    rw [S.read_eval, smul_sum]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h
    rw [smul_comm ((-1:R)^d) (c j)]

theorem capL_congr (A : X.Subcomplex) (c c' : Chains R X m)
    (h : (relations R A m).mkQ c = (relations R A m).mkQ c')
    (d : ℕ) (hd : d ≤ m) : S.capL A c d = S.capL A c' d := by
  apply LinearMap.ext
  intro a
  let g := S.pair (n := m) a.val (S.cls (q := m-d) A)
  let L := Finsupp.linearCombination R g
  have hz : relations R A m ≤ LinearMap.ker L := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
      exact S.pair_sub A _ hx
    · rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [L, boundary, map_sum, map_smul, Finsupp.linearCombination_single, one_smul]
      exact S.pair_closed a A x (by omega)
  have hs := LinearMap.mem_ker.mp (hz ((Submodule.Quotient.eq _).mp h))
  rw [map_sub, sub_eq_zero] at hs
  unfold L at hs
  rw [lc_eval, lc_eval] at hs
  rw [capL, capL, LinearMap.comp_apply, LinearMap.comp_apply, S.read_eval, S.read_eval]
  exact hs

theorem image_eq (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (h : (relations R A m).mkQ c = α.val) (d : ℕ) (hd : d ≤ m) :
    S.image A α d = (S.capL A c d).range := by
  rw [image, S.capL_congr A _ c ((represents A α).2.trans h.symm) d hd]

end Transport

end
end CapVolume
