module

public import Proofs.Geo.Chamber

/-! Moving between adjacent stages by Mayer–Vietoris. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ}

def realAt (j : ℕ) : Pt →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.proj j)
def imagAt (j : ℕ) : Pt →ₗ[ℝ] ℝ := Complex.imLm.comp (LinearMap.proj j)

lemma re_cont (j : ℕ) : Continuous (realAt j) := Complex.continuous_re.comp (continuous_apply _)
lemma im_cont (j : ℕ) : Continuous (imagAt j) := Complex.continuous_im.comp (continuous_apply _)

variable {S : Pt → Prop} {p : Pt →ₗ[ℝ] ℝ} {a b : Sc A (Sphere N) (n+1)}

lemma Stage.axis {W : Set (Sphere N)} (h : Stage {x | S x.val} (bd a))
    (ho : IsOpen {x : Sphere N | S x.val}) (hc : Continuous p)
    (hu : Contraction (chamber (N:=N) S p)) (hv : Contraction (chamber (N:=N) S (-p)))
    (hw : ∀ x : Sphere N, x ∈ W ↔ S x.val ∨ p x.val ≠ 0)
    (ha : Inside (chamber S p) a) (hb : Inside (chamber S (-p)) b)
    (e : bd a = bd b) : Stage W (a-b) := by
  have q : chamber (N:=N) S p ∩ chamber S (-p) = {x | S x.val} := by
    ext x; simp [chamber];by_cases e : S x.val <;> simp [e]; intro t; exact t.le
  have w : W = chamber S p ∪ chamber S (-p) := by
    ext x
    rw [hw]
    change _ ↔ (S _ ∨ 0 < p x.val) ∨ (S _ ∨ 0 < -p x.val)
    rw [ne_iff_lt_or_gt,neg_pos]
    tauto
  rw [←q] at h
  rw [w]
  exact h.next (open_cover (chamber_open ho hc) (chamber_open ho hc.neg)) hu hv ha hb e

lemma Stage.real (h : Stage (Live N j) (bd a)) (hj : 2*j < N)
    (ha : Inside (chamber (prior j) (realAt j)) a)
    (hb : Inside (chamber (prior j) (-realAt j)) b) (e : bd a = bd b) :
    Stage (Half N j) (a-b) := by
  apply Stage.axis (S:=prior j) (p:=realAt j) h (live_open _ _) (re_cont _) _ _
    (fun _ => Iff.rfl) ha hb e
  · exact chamber_contraction (y:=pole hj (u:=1) (by simp) (Or.inr (by simp))) (prior_inv _ _)
      (by change 0 < ((Pi.single j (1:ℂ) : Pt) j).re;simp)
  · exact chamber_contraction (y:=pole hj (u:= -1) (by simp) (Or.inr (by simp))) (prior_inv _ _)
      (by change 0 < -((Pi.single j (-1:ℂ) : Pt) j).re;simp)

lemma Stage.imag (h : Stage (Half N j) (bd a)) (hj : 2*j+1 < N)
    (ha : Inside (chamber (middle j) (imagAt j)) a)
    (hb : Inside (chamber (middle j) (-imagAt j)) b) (e : bd a = bd b) :
    Stage (Live N (j+1)) (a-b) := by
  have hw (x : Sphere N) : x ∈ Live N (j+1) ↔ middle j x.val ∨ imagAt j x.val ≠ 0 := by
    change _ ↔ (prior j x.val ∨ (x.val j).re ≠ 0) ∨ (x.val j).im ≠ 0
    constructor
    · rintro ⟨i,p,q⟩
      by_cases t : i=j
      · subst i
        by_contra! h
        exact q (Complex.ext h.1.2 h.2)
      exact Or.inl (Or.inl ⟨i,by omega,q⟩)
    rintro ((⟨i,p,q⟩|p)|p)
    · exact ⟨i,by omega,q⟩
    · exact ⟨j,by omega,fun e => p (by rw [e];rfl)⟩
    exact ⟨j,by omega,fun e => p (by rw [e];rfl)⟩
  apply Stage.axis (S:=middle j) (p:=imagAt j) h (half_open _ _) (im_cont _) _ _ hw ha hb e
  · exact chamber_contraction (y:=pole (by omega : 2*j < N) (u:=Complex.I) (by simp) (.inl hj))
      (middle_inv _ (by simp)) (by change 0 < ((Pi.single j Complex.I : Pt) j).im;simp)
  · exact chamber_contraction (y:=pole (by omega : 2*j < N) (u:= -Complex.I) (by simp) (.inl hj))
      (middle_inv _ (by simp)) (by change 0 < -((Pi.single j (-Complex.I) : Pt) j).im;simp)

end CyclicBar.Geo
