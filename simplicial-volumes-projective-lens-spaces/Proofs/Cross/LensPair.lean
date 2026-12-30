module

public import Proofs.Cross.CrossBasis

/-! Integral and arbitrary-coefficient orientations on products of odd lens spaces. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {s : ℕ} [NeZero s]

abbrev PairLens (r k s j : ℕ) [NeZero r] [NeZero s] := Odd r k × Odd s j
def pairDim (k j : ℕ) := 2*k+1+(2*j+1)

def pairClass (r k s j : ℕ) [NeZero r] [NeZero s] :
    Sc A (PairLens r k s j) (pairDim k j+1) :=
  joinChains _ (oddClass r k) (oddClass s j)

lemma pair_basis (u : 1 < r) (v : 1 < s) (k j : ℕ) :
    Basis Set.univ (pairClass (A:=A) r k s j) := by
  obtain ⟨o⟩ := odd_orientation A r k
  exact o.cross_basis (by omega) (fun _ q => (all_windows k r u).high _ q)
    (all_windows j s v) (odd_basis s j)

lemma pair_class_change {B : Type} [CommRing B] (φ : A →+* B) (r k s j : ℕ) [NeZero r] [NeZero s] :
    coeff φ (pairClass r k s j) = pairClass r k s j := by
  rw [pairClass,coeff_join,coeff_oddClass,coeff_oddClass,pairClass]

lemma pair_basis_change {B : Type} [CommRing B] (φ : A →+* B) (u : 1 < r) (v : 1 < s)
    {z : Sc A (PairLens r k s j) (pairDim k j+1)} (h : Basis Set.univ z) :
    Basis Set.univ (coeff φ z) := by
  obtain ⟨a,t,e⟩ := (pair_basis u v k j).units h
  have g := coeff_fills φ e
  rw [map_sub,coeff_smul,pair_class_change] at g
  apply ((pair_basis u v k j).mul (t.map φ)).replace _ g
  change bd _ = 0
  rw [←coeff_bd,show bd z = 0 from h.2.1,map_zero]

lemma narrow_other {x : Sc A X (m+2)} {y : Sc A Y (n+1)} (o : Orientation y)
    (g : Basis Set.univ x) {d : ℕ} (q : d = n+m+2)
    {w : Sc A (X × Y) d} {a : A} (u : IsUnit a) (e : Cycle w)
    (h : Fills Set.univ (w-a • joinChains _ x y)) :
    ∃ c : Sc A X (m+2), Basis Set.univ c ∧ c.support.card ≤ w.support.card := by
  subst d
  exact o.narrow_right g u e h

lemma pair_lowers (u : 1 < r) (v : 1 < s)
    {z : Sc A (PairLens r k s j) (pairDim k j+1)} (h : Basis Set.univ z) :
    sv A r k ≤ z.support.card ∧ sv A s j ≤ z.support.card := by
  obtain ⟨a,t,e⟩ := (pair_basis u v k j).units h
  obtain ⟨o⟩ := odd_orientation A r k
  obtain ⟨p⟩ := odd_orientation A s j
  obtain ⟨_,g,f⟩ := o.narrow_left (odd_basis s j) t h.2.1 e
  obtain ⟨_,l,d⟩ := narrow_other p (odd_basis r k)
    (by unfold pairDim;omega : pairDim k j+1 = 2*j+1+2*k+2) t h.2.1 e
  exact ⟨(sv_le l).trans d,(sv_le g).trans f⟩

lemma pair_uppers (u : 1 < r) (v : 1 < s) (k j : ℕ) :
    ∃ z : Sc A (PairLens r k s j) (pairDim k j+1), Basis Set.univ z ∧
      z.support.card ≤ sv A r k * sv A s j * (pairDim k j).choose (2*j+1) := by
  obtain ⟨x,g,b⟩ := sv_min A r k
  obtain ⟨y,h,c⟩ := sv_min A s j
  obtain ⟨o⟩ := odd_orientation A r k
  have p := o.cross_basis (by omega) (fun _ q => (all_windows k r u).high _ q)
    (all_windows j s v) h
  obtain ⟨a,l,d⟩ := (odd_basis _ _).units g
  refine ⟨joinChains _ x y,(p.mul l).replace (join_cycle _ _ rfl g.2.1 h.2.1) ?_,?_⟩
  · have t := join_left_fill _ _ (rfl : 2*k+1+(2*j+1) = pairDim k j) d h.2.1
    rwa [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply] at t
  rw [←b,←c]
  exact card_join _ _

end CyclicBar.Geo
