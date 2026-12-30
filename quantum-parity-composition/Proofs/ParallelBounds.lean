module

public import Proofs.ParallelCoset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact comparison of all three errors for a single missing character. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Code
open Finset
open scoped Classical symmDiff

variable {A : Type} [Fintype A] [DecidableEq A] {q r l : ℕ} {D : Finset (Finset A)}

def missing (D : Finset (Finset A)) (r : ℕ) :=
  sInf {m : ℕ | ∃ s : Finset A,#{u ∈ D | r < #(u ∆ s)} = m}

omit [Fintype A] in
theorem missing_attained (D : Finset (Finset A)) (r : ℕ) :
    ∃ s : Finset A,#{u ∈ D | r < #(u ∆ s)} = missing D r :=
  Nat.sInf_mem (s:={m : ℕ | ∃ s : Finset A,#{u ∈ D | r < #(u ∆ s)} = m}) ⟨_,∅,rfl⟩

omit [Fintype A] in
theorem access (h : lin D) (r : ℕ) :
    0 < #D-missing D r ∧
    (∀ s : Finset A,#{u ∈ D | #(u ∆ s) ≤ r} ≤ #D-missing D r) ∧
    ∃ s : Finset A,#{u ∈ D | #(u ∆ s) ≤ r} = #D-missing D r := by
  have e (s : Finset A) :
      #{u ∈ D | r < #(u ∆ s)} + #{u ∈ D | #(u ∆ s) ≤ r} = #D := by
    simpa using card_filter_add_card_filter_not (s:=D) (fun u => r < #(u ∆ s))
  have b (s : Finset A) : #{u ∈ D | #(u ∆ s) ≤ r} ≤ #D-missing D r := by
    have hh : missing D r ≤ #{u ∈ D | r < #(u ∆ s)} :=
      Nat.sInf_le (s:={m : ℕ | ∃ s : Finset A,#{u ∈ D | r < #(u ∆ s)} = m}) ⟨s,rfl⟩
    have := e s
    omega
  obtain ⟨s,hs⟩ := missing_attained D r
  refine ⟨lt_of_lt_of_le (card_pos.mpr ?_) (b ∅),b,s,?_⟩
  · exact ⟨∅,mem_filter.mpr ⟨h.1,by simp⟩⟩
  have := e s;omega

theorem sos_lower (h : lin D) (hm : ∀ s : Finset A, #{u ∈ D | #(u ∆ s) ≤ r} ≤ l)
    (hl : l ≤ #D) (hd : 1 < #D) (hp : 0 < l) :
    (#D-l:ℝ)/((#D-l:ℝ)+(#D-1:ℝ)*l) ≤ sosError (test D) r := by
  have z : 0 < (#D-l:ℝ)+(#D-1:ℝ)*l := add_pos_of_nonneg_of_pos
    (sub_nonneg.mpr (Nat.cast_le.mpr hl)) (mul_pos (sub_pos.mpr (by exact_mod_cast hd)) (by positivity))
  refine le_csInf ⟨1/2, by norm_num,(parallel_fair _ _).decision.relaxed⟩ ?_
  rintro ε ⟨_,p,⟨I,_,f,hf,he⟩,_,ht⟩
  have hu := leakage (ε:=ε) h hm hl f hf
    (fun x hx => by rw [he]; specialize ht x;rw [hx,ite_eq_left rfl,abs_le] at ht;linarith)
    (fun x hx => by rw [he]; specialize ht x;simp [hx,abs_le] at ht;exact ht.2)
  rw [div_le_iff₀ z];linarith

theorem chain (h : lin D) (hd : 1 < #D) (r : ℕ) :
    let m : ℝ := missing D r
    let d : ℝ := #D
    m/(m+(d-m)*(d-1)) ≤ sosError (test D) r ∧
    sosError (test D) r ≤ error (test D) r ∧
    error (test D) r ≤ parallelError (test D) r ∧
    parallelError (test D) r ≤ m^2/(m^2+(d-m)^2) := by
  obtain ⟨hp,hm,s,hs⟩ := access h r
  have he := Nat.cast_sub (R:=ℝ) (show missing D r ≤ #D by omega)
  have hl := sos_lower h hm (Nat.sub_le _ _) hd hp
  have hu := parallel_cosine h s hs hp
  rw [he,sub_sub_cancel,mul_comm ((#D:ℝ)-1)] at hl
  rw [he,sub_sub_cancel] at hu
  obtain ⟨a,b⟩ := errors_ordered (test D) r
  exact ⟨hl,a,b,csInf_le ⟨0,fun _ e => e.1⟩ ⟨by positivity,hu⟩⟩

theorem singleton_missing (h : lin D) (hd : 1 < #D) (hm : missing D r = 1) :
    let e := 1/(1+(#D-1:ℝ)^2)
    sosError (test D) r = e ∧ error (test D) r = e ∧ parallelError (test D) r = e := by
  have hh := chain h hd r
  simp only [hm,Nat.cast_one,one_pow,←sq] at hh
  exact ⟨le_antisymm (hh.2.1.trans (hh.2.2.1.trans hh.2.2.2)) hh.1,
    le_antisymm (hh.2.2.1.trans hh.2.2.2) (hh.1.trans hh.2.1),
    le_antisymm hh.2.2.2 ((hh.1.trans hh.2.1).trans hh.2.2.1)⟩

end ParityComposition.Code
