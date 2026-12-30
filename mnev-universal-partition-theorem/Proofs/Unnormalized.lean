module

public import Proofs.Statement

@[expose] public noncomputable section

namespace Mnev
variable {N K E : Type}

/-- Ordinary planar realizability without fixing any coordinates.
In particular an empty stratum gives a nonrealizable table. -/
def Feasible (f : K → MvPolynomial N ℤ)
    (χ : (K → Ordering) → E → E → E → Ordering) :=
  ∀ σ, (∃ p : E → ℝ × ℝ, ∀ i j k, orient (p i) (p j) (p k) = χ σ i j k) ↔
    ∃ x, ∀ l, sgn (value (f l) x) = σ l

def area (p q r : ℝ × ℝ) :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

def frame (a b c p : ℝ × ℝ) :=
  (area a p c / area a b c,area a b p / area a b c)

lemma frame_orient (a b c p q r : ℝ × ℝ) (h : 0 < area a b c) :
    orient (frame a b c p) (frame a b c q) (frame a b c r) = orient p q r := by
  change sgn (area _ _ _) = sgn (area p q r)
  apply (sgn_pos h _).symm.trans
  congr 1
  simp only [frame,area]
  unfold area at h
  field_simp
  ring

lemma Partition.feasible {f : K → MvPolynomial N ℤ} {a b c u : E} {r : N → Fin 4 → E}
    {t : K → Fin 3 → E} {χ : (K → Ordering) → E → E → E → Ordering}
    (h : Partition f a b c u r t χ) : Feasible f χ := by
  obtain ⟨_,_,basis,_,_,_,_,read,produce⟩ := h
  intro σ
  constructor
  · rintro ⟨p,hp⟩
    have pos : 0 < area (p a) (p b) (p c) := pos_iff.mp ((hp a b c).trans (basis σ))
    let P (i) := frame (p a) (p b) (p c) (p i)
    have z (x y : ℝ × ℝ) : area x y y = 0 := by unfold area; ring
    have q : Realizes a b c (χ σ) P := by
      refine ⟨?_,?_,?_,fun i j k => (frame_orient _ _ _ _ _ _ pos).trans (hp i j k)⟩
      · simp [P,frame,area]
      · simp [P,frame,z,div_self pos.ne']
      · simp [P,frame,z,div_self pos.ne']
    exact ⟨_,(read σ P q).2⟩
  rintro ⟨x,hx⟩
  obtain ⟨p,hp,_⟩ := produce x
  rw [show (fun l => sgn (value (f l) x)) = σ from funext hx] at hp
  exact ⟨p,hp.2.2.2⟩

end Mnev
