module

public import Proofs.Cross.Slice
public import Proofs.Cross.RestrictFill

/-! A local test for top-dimensional cycles on products. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

structure Probe (A X Y : Type) [CommRing A] [TopologicalSpace X] [TopologicalSpace Y] (m : ℕ) where
  cut : ∀ n : ℕ, Sc A (X × Y) (m+n+1) →ₗ[A] Sc A Y (n+1)
  inside : ∀ {S : Set Y} {n} {z : Sc A (X × Y) (m+n+1)},
    Inside (overD X S) z → Inside S (cut n z)
  comm : ∀ {n} (z : Sc A (X × Y) (m+n+2)), cut n (bd z) = (-1:A)^m • bd (cut (n+1) z)
  first : ∀ z, Cycle z → bd (cut 0 z) = 0 → Fills Set.univ (push (footX X Y) z)

lemma sign_sq (A : Type) [CommRing A] (m : ℕ) : (-1:A)^m * (-1:A)^m = 1 := by
  rw [←mul_pow,mul_neg_one,neg_neg,one_pow]

namespace Probe
variable {S T : Set Y} {P : Probe A X Y m}

def Detects (P : Probe A X Y m) (S : Set Y) (n : ℕ) :=
  ∀ z : Sc A (X × Y) (m+n+1), Inside (overD X S) z → Cycle z → Fills S (P.cut n z) →
    Fills (overD X S) z

variable (P)

lemma bd_cut (z : Sc A (X × Y) (m+n+2)) : bd (P.cut (n+1) z) = (-1:A)^m • P.cut n (bd z) := by
  rw [P.comm,smul_smul,sign_sq,one_smul]

lemma cycle {z : Sc A (X × Y) (m+n+2)} (e : Cycle z) : Cycle (P.cut (n+1) z) := by
  change bd z = 0 at e
  change bd _ = 0
  rw [P.bd_cut,e,map_zero,smul_zero]

lemma fills {z : Sc A (X × Y) (m+n+1)} (e : Fills (overD X S) z) : Fills S (P.cut n z) := by
  obtain ⟨w,h,rfl⟩ := e
  exact ⟨_,(P.inside h).smul ((-1:A)^m),by rw [map_smul,P.comm]⟩

lemma initial (h : Contraction S) : P.Detects S 0 := by
  rintro z l e ⟨c,_,g⟩
  apply fills_row h l e
  exact P.first z e (by rw [←g,bd_bd])

lemma separate (l : 0 < m) (u : IsOpen S) (v : IsOpen T) (d : Disjoint S T)
    (g : P.Detects S n) (h : P.Detects T n) : P.Detects (S ∪ T) n := by
  intro z t e f
  have b : Disjoint (overD X S) (overD X T) := Set.disjoint_left.mpr
    fun _ x y => Set.disjoint_left.mp d x y
  obtain ⟨x,y,hx,hy,rfl⟩ := direct_split (u.preimage continuous_snd) (v.preimage continuous_snd) b t
  change bd _ = 0 at e
  rw [map_sub,sub_eq_zero] at e
  have q : ∀ {a : ℕ} {c : Sc A (X × Y) a}, 0 < a → Inside (overD X S) c →
      Inside (overD X T) c → c = 0 := by
    rintro (_|a) c p w r
    · contradiction
    exact separate_zero b w r
  have a : bd x = 0 := q (by omega) (inside_bd hx) (e.symm ▸ inside_bd hy)
  rw [map_sub] at f
  have j := fill_disjoint u v d (P.inside hx) (P.inside hy) f
  exact ((g x hx a j.1).mono Set.subset_union_left).sub
    ((h y hy (e.symm.trans a) j.2).mono Set.subset_union_right)

lemma on_patch (l : 0 < m) (h : Patch S) : P.Detects S 0 := by
  induction h with
  | empty =>
    intro z t _ _
    rw [no_chain t]
    exact fills_zero _
  | one _ g => exact P.initial g
  | join a b d g h => exact P.separate l a.isOpen b.isOpen d g h

end Probe

end CyclicBar.Geo
