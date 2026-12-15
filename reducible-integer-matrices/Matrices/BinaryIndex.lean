module

public import Matrices.BinaryHermite
public import Matrices.BinaryCovolume

@[expose] public section


namespace Matrices
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v x y : E} {a b a' b' : ℕ} {c : Fin a} {c' : Fin a'}

theorem hermite_area (u v : E) (a b : ℕ) (c : Fin a) :
    binaryArea ((a:ℤ) • u) ((c.val:ℤ) • u + (b:ℤ) • v) = (a:ℝ)*b * binaryArea u v := by
  simpa [abs_of_nonneg (show (0:ℝ) ≤ a * (b:ℝ) by positivity)] using
    binaryArea_int_change u v a 0 c.val b

theorem hermite_exists_of_area (u v : E) (h : 0 < binaryArea x y)
    (hx : x ∈ span ℤ ({u,v} : Set E)) (hy : y ∈ span ℤ ({u,v} : Set E)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∃ c : Fin a,
      span ℤ ({x,y} : Set E) = hermiteLattice u v a b c := by
  have hs : span ℤ ({x,y} : Set E) ≤ span ℤ ({u,v} : Set E) := by
    apply span_le.mpr
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  obtain ⟨i,j,rfl⟩ := mem_span_pair.mp hx
  obtain ⟨k,l,rfl⟩ := mem_span_pair.mp hy
  have ht : i*l-j*k ≠ 0 := by
    rintro hz
    rw [binaryArea_int_change,hz,Int.cast_zero,abs_zero,zero_mul] at h
    exact lt_irrefl _ h
  apply hermite_exists _ _ _ hs ht
  · exact mem_span_pair.mpr ⟨l,-j,by module⟩
  · exact mem_span_pair.mpr ⟨-k,i,by module⟩

theorem BinaryReduced.hermite_coeff (h : BinaryReduced u v) (i j : ℤ)
    (hm : i • u + j • v ∈ hermiteLattice u v a b c) :
    ∃ k l : ℤ, k*a+l*c.val = i ∧ l*b = j := by
  obtain ⟨k,l,he⟩ := mem_span_pair.mp hm
  have hh : (k*a+l*c.val-i) • u + (l*b-j) • v = 0 := by
    convert sub_eq_zero.mpr he using 1
    module
  have hh' := h.no_relation _ _ hh
  exact ⟨k,l,sub_eq_zero.mp hh'.1,sub_eq_zero.mp hh'.2⟩

theorem BinaryReduced.hermite_divides (h : BinaryReduced u v) (hb : 0 < b)
    (he : hermiteLattice u v a' b' c' ≤ hermiteLattice u v a b c) :
    a ∣ a' ∧ b ∣ b' := by
  obtain ⟨k,l,h₁,h₂⟩ := h.hermite_coeff (a':ℤ) 0 (a := a) (b := b) (c := c) (he (by
    simp only [zero_smul,add_zero]
    exact subset_span (by simp)))
  have hl := (mul_eq_zero.mp h₂).resolve_right (by omega)
  rw [hl,zero_mul,add_zero] at h₁
  obtain ⟨_,m,_,hm⟩ := h.hermite_coeff (c'.val:ℤ) (b':ℤ) (a := a) (b := b) (c := c)
    (he (subset_span (by simp)))
  exact ⟨by exact_mod_cast (show (a:ℤ) ∣ a' from ⟨k,by rw [mul_comm,h₁]⟩),
    by exact_mod_cast (show (b:ℤ) ∣ b' from ⟨m,by rw [mul_comm,hm]⟩)⟩

theorem BinaryReduced.hermite_unique (h : BinaryReduced u v) (hb : 0 < b) (hb' : 0 < b')
    (he : hermiteLattice u v a b c = hermiteLattice u v a' b' c') :
    a = a' ∧ b = b' ∧ c.val = c'.val := by
  have hd := h.hermite_divides hb he.ge
  have hd' := h.hermite_divides hb' he.le
  obtain rfl := Nat.dvd_antisymm hd.1 hd'.1
  obtain rfl := Nat.dvd_antisymm hd.2 hd'.2
  obtain ⟨k,l,h₁,h₂⟩ := h.hermite_coeff c'.val (b:ℤ) (a := a) (b := b) (c := c)
    (he.ge (subset_span (by simp)))
  have hl : l = 1 := mul_right_cancel₀ (show (b:ℤ) ≠ 0 by omega) (by rwa [one_mul])
  rw [hl,one_mul] at h₁
  have hm := congrArg (fun x : ℤ => x % a) h₁
  rw [Int.add_emod,Int.mul_emod_left,zero_add,Int.emod_emod,
    Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hm
  exact ⟨rfl,rfl,by omega⟩

end Matrices
