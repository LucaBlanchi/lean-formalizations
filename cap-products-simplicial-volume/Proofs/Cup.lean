module

public import Proofs.Shorten

@[expose] public section

open scoped Simplicial
open Finset CategoryTheory
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {R : Type v} [CommRing R] {m n d e q : ℕ}

theorem front_front (x : X _⦋m⦌) (hd : d ≤ n) :
    front d (front n x) = front d x := by
  have he : segment d n 0 ≫ segment n m 0 = segment d m 0 := by
    ext j
    have hj : j.val < d+1 := j.isLt
    change min (0 + min (0+j.val) n) m = min (0+j.val) m
    omega
  unfold front
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, he]

theorem back_front (x : X _⦋m⦌) (h : d+e ≤ m) :
    back e (front (d+e) x) = front e (back (m-d) x) := by
  have he : segment e (d+e) (d+e-e) ≫ segment (d+e) m 0 =
      segment e (m-d) 0 ≫ segment (m-d) m (m-(m-d)) := by
    ext j
    have hj : j.val < e+1 := j.isLt
    change min (0 + min (d+e-e+j.val) (d+e)) m =
      min (m-(m-d) + min (0+j.val) (m-d)) m
    omega
  unfold front back
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, he]

theorem back_back (x : X _⦋m⦌) (h : q ≤ n) (hn : n ≤ m) :
    back q (back n x) = back q x := by
  have he : segment q n (n-q) ≫ segment n m (m-n) = segment q m (m-q) := by
    ext j
    have hj : j.val < q+1 := j.isLt
    change min (m-n + min (n-q+j.val) n) m = min (m-q+j.val) m
    omega
  unfold back
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, he]

theorem cup_exists (a : cocycles R X d) (b : cocycles R X e) :
    ∃ u, Cup a b u := by
  let v := fun x : X _⦋d+e⦌ => a.val (front d x) * b.val (back e x)
  have h : Closed R v := by
    intro x
    have ha : ∀ y, δ R a.val y = 0 := a.property
    have hb : ∀ y, δ R b.val y = 0 := b.property
    exact (leibniz a.val b.val x rfl).trans (by rw [ha, hb, zero_smul, smul_zero, smul_zero, zero_add])
  exact ⟨⟨v,h⟩,fun _ => rfl⟩

theorem evalCap_congr (A : X.Subcomplex) (c c' : Chains R X m) (a : cocycles R X d)
    (h : (relations R A m).mkQ c = (relations R A m).mkQ c') (hq : d+q=m) :
    evalCap A c a q = evalCap A c' a q := by
  rw [show q = m-d by omega]
  exact DFunLike.congr_fun (cap_congr A c c' h d (by omega)) a

theorem evalCap_assoc (A : X.Subcomplex) (c : Chains R X m)
    (a : cocycles R X d) (b : cocycles R X e) (u : cocycles R X (d+e)) (hu : Cup a b u)
    (β : homology R A (m-d)) (hβ : cap A c d a = β.val) (hq : d+e+q=m) :
    evalCap A c u q = evalCap A (representative A β) b q := by
  let z := ∑ j : c.support, (c j * a.val (front d j.val)) •
    (Finsupp.single (back (m-d) j.val) (1:R))
  have hz : (relations R A (m-d)).mkQ z = β.val := by
    refine Eq.trans ?_ hβ
    unfold z
    rw [map_sum]
    exact sum_congr rfl fun j _ => map_smul _ _ _
  rw [← evalCap_congr A z _ b (hz.trans (represents A β).2.symm) (by omega : e+q=m-d)]
  let g := fun y : X _⦋m-d⦌ => b.val (front e y) • classOf R A (back q y)
  have hL : evalCap A z b q = Finsupp.linearCombination R g z := by
    rw [lc_eval]
    exact sum_congr rfl fun j _ => mul_smul _ _ _
  rw [hL]
  unfold z
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  change (c j * u.val (front (d+e) j.val)) • classOf R A (back q j.val) = _
  rw [map_smul, Finsupp.linearCombination_single, one_smul]
  unfold g
  rw [hu, front_front _ (by omega : d ≤ d+e), back_front _ (by omega : d+e ≤ m),
    back_back _ (by omega : q ≤ m-d) (by omega : m-d ≤ m), ← mul_assoc, mul_smul]

theorem product_path (A : X.Subcomplex) (α : homology R A m)
    (γ : homology R A n) (s : ℕ) (u : cocycles R X d) (hp : EvenProduct R X s u)
    (hn : d+n=m) (hg : evalCap A (representative A α) u n = γ.val) :
    CapPath R A s α γ := by
  induction hp generalizing m with
  | @one d a hd he =>
    have h : n = m-d := by omega
    subst n
    exact .cons hd he (by omega) a hg (.nil _)
  | @cons s d e a hd he b _ u hu ih =>
    let c := representative A α
    let β : homology R A (m-d) := ⟨cap A c d a,
      cap_is_cycle A c (represents A α).1 d (by omega) a⟩
    refine .cons hd he (by omega) a (show cap A c d a = β.val from rfl) ?_
    apply ih β (by omega : e+n=m-d)
    exact (evalCap_assoc A c a b u hu β rfl hn).symm.trans hg

end
end CapVolume
