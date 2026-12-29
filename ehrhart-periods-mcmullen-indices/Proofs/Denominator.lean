module

public import Proofs.Realize
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
namespace EhrhartCaps
open Finset Polynomial
variable {d D : ℕ} {p : ℕ → ℕ} {P : Set (Fin d → ℝ)}

theorem prog_unique {A B : ℚ[X]} {a b : ℕ} (h : 0 < a)
    (e : ∀ n : ℕ, A.eval (↑(n*a+b:ℕ)) = B.eval (↑(n*a+b:ℕ))) : A = B := by
  let f (n : ℕ) := (↑(n*a+b:ℕ) : ℚ)
  have hi : Function.Injective f := by
    intro m n hmn
    change (↑(m*a+b:ℕ):ℚ) = ↑(n*a+b:ℕ) at hmn
    exact Nat.eq_of_mul_eq_mul_right h (Nat.add_right_cancel (Nat.cast_injective hmn))
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  exact e n

theorem Profile.bound (h : Profile p P) (hP : Polytope P D) (hD : 0 < D)
    (hp : ∀ i < d, 0 < p i) : (range d).lcm p ∣ D := by
  obtain ⟨c,hc,ht,h⟩ := h
  let M := (range d).lcm p
  have hm : 0 < M := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi =>
    (hp i (mem_range.mp hi)).ne')
  let F (t : ℕ) : ℚ[X] := ∑ i ∈ range (d+1), C (c i t) * X^i
  have he (u : ℕ) : L P u = (F u).eval (u:ℚ) := by simp [hc,F,eval_finsetSum]
  have hF (u k : ℕ) (hk : M ∣ k) : F (u+k) = F u := by
    apply sum_congr rfl
    intro i hi
    have e : c i (u+k) = c i u := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hi)) with hi|rfl
      · exact (h i hi k).mpr ((dvd_lcm (mem_range.mpr hi)).trans hk) u
      · rw [ht,ht u]
    rw [e]
  apply Finset.lcm_dvd
  intro i hi
  apply (h i (mem_range.mp hi) D).mp
  intro t
  obtain ⟨Q,hQ⟩ := residue_poly t hP
  have hh (u : ℕ) : Q = (F (u*D+t)).comp (X*C (D:ℚ)+C (t:ℚ)) := by
    apply prog_unique (b:=u) hm
    intro n
    rw [← hQ];dsimp only; rw [he,show (n*M+u)*D+t = u*D+t+n*D*M by ring,
      hF _ _ (dvd_mul_left _ _),eval_comp]
    push_cast
    simp only [eval_add,eval_mul,eval_C,eval_X]
    ring_nf
  have eq : F (t+D) = F t := by
    apply prog_unique (b:=t) hD
    intro n
    have h1 := congrArg (eval (n:ℚ)) ((hh 1).symm.trans (hh 0))
    simpa [eval_comp,add_comm t D] using h1
  have h1 : i ∈ range (d+1) := mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))
  simpa [F,finsetSum_coeff,coeff_C_mul_X_pow,h1] using congrArg (fun Q => Q.coeff i) eq

theorem prescribe_both {m : ℕ → ℕ} (hd : 0 < d)
    (hp : ∀ i < d, 0 < p i) (hm : ∀ i < d, 0 < m i) (ht : m d = 1)
    (hc : ∀ i < d, m (i+1) ∣ m i) (hpm : ∀ i < d, p i ∣ m i)
    (he : p (d-1) = m (d-1)) (s : Bool) :
    ∃ P : Set (Fin d → ℝ), (interior P).Nonempty ∧
      (s = true → ∀ x ∈ P, -x ∈ P) ∧ Formula p P (if s then 2 else 1) ∧
      Profile p P ∧ Polytope P (m 0) ∧ Indices m P := by
  have hc' (i : ℕ) (hi : i < d) (t : ℕ) (ht : t ≤ i) : m i ∣ m t := by
    induction i with
    | zero => rw [show t = 0 by omega]
    | succ i ih =>
      rcases lt_or_eq_of_le ht with h|rfl
      · exact (hc i (by omega)).trans (ih (by omega) (by omega))
      · exact dvd_rfl
  have h : ∃ P : Set (Fin d → ℝ), Polytope P (m 0) ∧ (interior P).Nonempty ∧
      Indices m P ∧ (s = true → ∀ x ∈ P, -x ∈ P) ∧ Formula p P (if s then 2 else 1) := by
    by_cases h : d=1
    · subst d
      exact realize_line (hp 0 hd) he ht (hpm _ hd) s
    obtain ⟨P,hP,h0,hi,hs,hf⟩ := realize_high (by omega) hp (hm _ hd) hm
      (fun i h => hc' i h _ (Nat.zero_le _)) hc' ht hpm he s
    exact ⟨P,hP,⟨_,h0⟩,hi,hs,hf⟩
  obtain ⟨P,hP,h0,hi,hs,hf⟩ := h
  exact ⟨P,h0,hs,hf,hf.profile hp (by split <;> decide),hP,hi⟩

theorem prescribed_indices (hd : 0 < d) (hp : ∀ i < d, 0 < p i) (s : Bool)
    (hD : 0 < D) (hq : (range d).lcm p ∣ D) (ht : d = 1 → D = p 0) :
    ∃ P : Set (Fin d → ℝ), (interior P).Nonempty ∧
      (s = true → ∀ x ∈ P, -x ∈ P) ∧ Formula p P (if s then 2 else 1) ∧
      Profile p P ∧ Polytope P D ∧
      Indices (fun i => if i = 0 then D else ((range d).filter (i ≤ ·)).lcm p) P := by
  let m (i : ℕ) := if i=0 then D else ((range d).filter (i ≤ ·)).lcm p
  have hpos (i : ℕ) (_ : i < d) : 0 < m i := by
    unfold m
    split
    · exact hD
    · exact Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun t ht =>
        (hp t (mem_range.mp (mem_filter.mp ht).1)).ne')
  have htop : m d = 1 := by
    have e : (range d).filter (d ≤ ·) = ∅ := by ext;simp
    simp [m,hd.ne',e]
  have hc (i : ℕ) (_ : i < d) : m (i+1) ∣ m i := by
    simp only [m,Nat.succ_ne_zero,ite_false]
    split
    · exact (lcm_mono (filter_subset _ _)).trans hq
    · apply lcm_mono
      intro t ht
      exact mem_filter.mpr ⟨(mem_filter.mp ht).1,le_trans (Nat.le_succ _) (mem_filter.mp ht).2⟩
  have hpm (i : ℕ) (hi : i < d) : p i ∣ m i := by
    unfold m
    split
    · exact (dvd_lcm (mem_range.mpr hi)).trans hq
    · exact dvd_lcm (mem_filter.mpr ⟨mem_range.mpr hi,le_rfl⟩)
  have he : p (d-1) = m (d-1) := by
    refine Nat.dvd_antisymm (hpm _ (by omega)) ?_
    unfold m
    split
    · rw [ht (by omega),show d-1=0 by omega]
    · apply Finset.lcm_dvd
      intro i hi
      simp only [mem_filter,mem_range] at hi
      rw [show i=d-1 by omega]
  exact prescribe_both hd hp hpos htop hc hpm he s

end EhrhartCaps
