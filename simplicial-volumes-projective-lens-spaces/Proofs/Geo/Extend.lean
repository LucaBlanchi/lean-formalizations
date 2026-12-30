module

public import Proofs.Geo.Cost

/-! Extending a finite unnormalized bar cycle integrally to local coefficients. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

def atWord (w z : Word (ZMod r)) : ℤ := if z = w then 1 else 0

def level (r n : ℕ) [NeZero r] : Finset (Word (ZMod r)) :=
  univ.image (edges (n:=n) (G:=ZMod r))

lemma face_linear (f : Word (ZMod r) → A) (w : Word (ZMod r)) (t : w.length = n+1) :
    signed f w = ∑ z ∈ level r n, ((signed (atWord z) w : ℤ) : A) * f z := by
  obtain ⟨v,rfl⟩ := edges_all w t
  simp only [signed_eq,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (edges (v ∘ i.succAbove))]
  · simp [atWord]
  · intro z _ h
    simp [atWord,Ne.symm h]
  exact fun h => False.elim (h (mem_image_of_mem _ (mem_univ _)))

structure Integral (B : Batch (Word (ZMod r))) (k : ℕ) : Prop where
  degree : B.satisfies (fun w => w.length = 2*k+1)
  closed : ∀ f, B.apply (signed f) = 0
  once : B.apply (productTest k) = 1

variable {B : Batch (Word (ZMod r))}

lemma Integral.extend (h : Integral B k) (A : Type) [CommRing A] :
    Presented univ (fun i => (B.coeff i:A)) B.word k := by
  refine ⟨fun i _ => h.degree i,?_,?_⟩
  · intro f
    simp only [dataValue,fun i => face_linear f _ (h.degree i),mul_sum,←mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro w _
    have t := congrArg (Int.cast : ℤ → A) (h.closed (atWord w))
    simp only [Batch.apply,Int.cast_sum,Int.cast_mul,Int.cast_zero] at t
    rw [←sum_mul,t,zero_mul]
  have e := congrArg (Int.castRingHom A) h.once
  rw [map_one,Batch.apply,map_sum] at e
  simp only [map_mul,productTest,tests_map,Int.coe_castRingHom] at e
  rw [dataValue,e];exact isUnit_one

lemma Integral.trim (h : Integral B k) (A : Type) [CommRing A] :
    Presented (univ.filter (fun i => (B.coeff i:A) ≠ 0)) (fun i => (B.coeff i:A)) B.word k := by
  have t := h.extend A
  have e (f : Word (ZMod r) → A) :
      dataValue (univ.filter (fun i => (B.coeff i:A) ≠ 0)) (fun i => (B.coeff i:A)) B.word f =
      dataValue univ (fun i => (B.coeff i:A)) B.word f := by
    refine sum_subset (filter_subset _ _) fun i _ q => ?_
    have p : (B.coeff i:A) = 0 := by simpa using q
    simp [p]
  exact ⟨fun i _ => h.degree i,fun f => (e _).trans (t.closed f),by rw [e];exact t.detects⟩

lemma Integral.sv_le (h : Integral B k) (l : Local A p) (e : p ∣ r) :
    (sv A r k : ℝ) ≤ B.fee (supportFee A) := by
  have d := ((h.trim A).basis l e)
  have f := (Geo.sv_le d).trans (render_card _ _ _ _)
  have z : B.fee (supportFee A) = ((univ.filter (fun i => (B.coeff i:A) ≠ 0)).card : ℝ) := by
    simp only [Batch.fee,supportFee]
    rw [←sum_boole]
    apply sum_congr rfl
    intro i _
    simp [ite_not]
  rw [z]
  exact Nat.cast_le.mpr f

lemma Integral.nv_le (h : Integral B k) (e : p ∣ r) :
    nv ℤ_[p] r k ≤ B.fee (normFee p) :=
  (Geo.nv_le ((h.extend ℤ_[p]).basis (padic p) e)).trans (render_size _ _ _ _)

omit [NeZero r] in lemma shuffle_integral (B : Batch (ZMod r × ZMod r)) (t : Boundary B 1 r)
    (u : Once B) (l : 1 < r) (k : ℕ) : Integral (cycleBatch B 1 k) k :=
  ⟨cycle_degree _ _ _,cycle_closed _ _ t _,detected_cycle _ l u _⟩

end CyclicBar.Geo
