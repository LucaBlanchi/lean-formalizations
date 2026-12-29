module

public import Proofs.BundleDefs

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open CategoryTheory Module
namespace Tower

variable {Y : SSet.{u}} {N D s i j : ℕ}


theorem step_path (A : X.Subcomplex) (α : homology R A m) (β : homology R A n)
    (γ : homology R A q) (a : cocycles R X d) (hd : 0 < d) (he : d % 2 = 0)
    (h : d+n=m) (hc : evalCap A (representative A α) a n = β.val)
    (p : CapPath R A t β γ) : CapPath R A (t+1) α γ := by
  have hn : n=m-d := by omega
  subst n
  exact .cons hd he (by omega) a hc p

theorem path (T : Tower X K N D s) (hij : i ≤ j) (hj : j ≤ s) :
    CapPath K ⊥ (j-i) (T.C i) (T.C j) := by
  generalize he : j-i = l
  induction l generalizing i with
  | zero =>
    rw [show i=j by omega]
    exact .nil _
  | succ l ih =>
    have hi : i < s := by omega
    have hh := (Nat.mul_le_mul_right D hi).trans T.fits
    rw [Nat.succ_mul] at hh
    exact step_path _ _ (T.C (i+1)) _ T.a T.positive T.even
      (by rw [Nat.succ_mul]; omega) (T.step _ hi) (ih (by omega) (by omega))

theorem caps_inside (A : X.Subcomplex) (α : homology R A m) (β : homology R A n)
    (p : CapPath R A t α β) {q : ℕ} (hq : q ≤ n)
    (a : cocycles R X (n-q)) :
    ∃ b : cocycles R X (m-q),
      evalCap A (representative A α) b q = evalCap A (representative A β) a q := by
  induction p with
  | nil => exact ⟨_,rfl⟩
  | @cons s m n d α β γ hd he h c hc tail ih =>
    obtain ⟨b,hb⟩ := ih hq a
    have hqn : q ≤ m-d := by
      have drop : ∀ {i j l : ℕ} {u : homology R A i} {v : homology R A j},
          CapPath R A l u v → j ≤ i := by
        intro i j l u v p
        induction p with
        | nil => exact le_rfl
        | cons _ _ _ _ _ _ ih => exact ih.trans (Nat.sub_le _ _)
      exact hq.trans (drop tail)
    obtain ⟨u,hu⟩ := cup_exists c b
    have hv := (evalCap_assoc A (representative A α) c b u hu β hc (by omega : d+(m-d-q)+q=m)).trans hb
    have reindex : ∀ l, l = m-q → ∀ w : cocycles R X l, ∃ z : cocycles R X (m-q),
        evalCap A (representative A α) z q = evalCap A (representative A α) w q := by
      rintro _ rfl w
      exact ⟨w,rfl⟩
    obtain ⟨z,hz⟩ := reindex _ (by omega : d+(m-d-q)=m-q) u
    exact ⟨z,hz.trans hv⟩

end Tower

end
end CapVolume
