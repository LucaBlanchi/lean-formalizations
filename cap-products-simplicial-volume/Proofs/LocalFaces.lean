module

public import Proofs.LocalDefs
public import Proofs.Cap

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

theorem go_face (x : X _⦋n+1⦌) (i j k : ℕ) (hj : j ≤ n) (hk : k ≤ n) :
    S.go (face i x) j k =
      S.go x (if j < i then j else j+1) (if k < i then k else k+1) :=
  S.natural x (skip n i) ⟨j, by omega⟩ ⟨k, by omega⟩

theorem go_segment (x : X _⦋n⦌) (d k i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) (h : k+d ≤ n) :
    S.go (X.map (segment d n k).op x) i j = S.go x (k+i) (k+j) := by
  have hn := S.natural x (segment d n k) ⟨i, by omega⟩ ⟨j, by omega⟩
  change _ = S.go x (min (k+i) n) (min (k+j) n) at hn
  rwa [min_eq_left (by omega : k+i ≤ n), min_eq_left (by omega : k+j ≤ n)] at hn

def pair (a : X _⦋d⦌ → Fin t → R) (b : X _⦋q⦌ → (Fin t → R) →ₗ[R] V)
    (x : X _⦋n⦌) := b (back q x) (S.go x 0 (n-q) (a (front d x)))

def dualDiff (b : X _⦋q⦌ → (Fin t → R) →ₗ[R] V) (x : X _⦋q+1⦌) :
    (Fin t → R) →ₗ[R] V :=
  ∑ i ∈ range (q+2), (-1:R)^i • ((b (face i x)).comp (S.go x 0 (start i)))

theorem start_le (i : ℕ) : start i ≤ 1 := by unfold start; split <;> omega
theorem start_iff (i : ℕ) : (if 0 < i then 0 else 0+1) = start i := by
  unfold start; split_ifs <;> omega

theorem first_pair (a : X _⦋d⦌ → Fin t → R) (b : X _⦋q⦌ → (Fin t → R) →ₗ[R] V)
    (x : X _⦋n+1⦌) (h : d+q ≤ n) (i : ℕ) (hi : i ≤ d) :
    S.pair a b (face i x) = b (back q x) (S.go x 0 (n+1-q)
      (S.go (front (d+1) x) (start i) 0 (a (face i (front (d+1) x))))) := by
  unfold pair
  rw [front_face_le x (by omega : d ≤ n) hi, back_face_lt x (by omega : q ≤ n)
    (by omega : i < n+1-q), S.go_face x i 0 (n-q) (by omega) (by omega),
    start_iff, ite_eq_right (by omega : ¬ n-q < i), show n-q+1 = n+1-q by omega]
  have hg := S.go_segment x (d+1) 0 (start i) 0
    ((start_le i).trans (by omega)) (by omega) (by omega)
  simp only [zero_add] at hg
  rw [show S.go (front (d+1) x) (start i) 0 = _ from hg, S.trans]

theorem last_pair (a : X _⦋d⦌ → Fin t → R) (b : X _⦋q⦌ → (Fin t → R) →ₗ[R] V)
    (x : X _⦋n+1⦌) (h : d+q ≤ n) (i : ℕ) :
    S.pair a b (face (n-q+1+i) x) = b (face (i+1) (back (q+1) x))
      (S.go (back (q+1) x) 0 (start (i+1)) (S.go x 0 (n-q) (a (front d x)))) := by
  unfold pair
  rw [front_face_gt x (by omega : d ≤ n) (by omega : d < n-q+1+i),
    back_face_ge x (by omega : q ≤ n) (by omega : n-q ≤ n-q+1+i),
    show n-q+1+i-(n-q) = i+1 by omega,
    S.go_face x _ 0 (n-q) (by omega) (by omega),
    ite_eq_left (by omega : 0 < n-q+1+i), ite_eq_left (by omega : n-q < n-q+1+i),
    show start (i+1) = 0 by simp [start], S.ident]

theorem middle_pair (a : X _⦋d⦌ → Fin t → R) (b : X _⦋q⦌ → (Fin t → R) →ₗ[R] V)
    (x : X _⦋n+1⦌) (i : ℕ) (hi : d < i) (hj : i+q ≤ n) :
    S.pair a b (face i x) = S.pair a b x := by
  unfold pair
  rw [front_face_gt x (by omega : d ≤ n) hi, back_face_lt x (by omega : q ≤ n)
    (by omega : i < n+1-q), S.go_face x i 0 (n-q) (by omega) (by omega),
    ite_eq_left (by omega : 0 < i), ite_eq_right (by omega : ¬ n-q < i), show n-q+1 = n+1-q by omega]

end Transport

end
end CapVolume
