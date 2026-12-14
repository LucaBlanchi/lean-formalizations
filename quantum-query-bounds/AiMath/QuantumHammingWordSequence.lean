module

public import AiMath.QuantumHammingWordOperator
public import AiMath.QuantumHammingCoherentFlags

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
namespace BitUnitaryWord

/-- Coherent concatenation of a known finite sequence; no intermediate
measurement and no query overhead at gate boundaries. -/
noncomputable def sequence {n : ℕ} {W : Type*} [Fintype W]
    (P : ℕ→BitUnitaryWord n W) : ℕ→BitUnitaryWord n W
  | 0=>free (LinearIsometryEquiv.refl ℂ _)
  | k+1=>(sequence P k).andThen (P k)

 theorem sequence_queries {n : ℕ} {W : Type*} [Fintype W]
    (P : ℕ→BitUnitaryWord n W) (T : ℕ) :
    (sequence P T).queries=∑k∈Finset.range T,(P k).queries := by
  induction T with
  | zero=>simp [sequence,free]
  | succ T ih=>simp only [sequence,andThen,ih,Finset.sum_range_succ]

 theorem sequence_queries_uniform {n : ℕ} {W : Type*} [Fintype W]
    (P : ℕ→BitUnitaryWord n W) (T q : ℕ) (h : ∀k<T,(P k).queries=q) :
    (sequence P T).queries=T*q := by
  rw [sequence_queries]
  calc
    (∑k∈Finset.range T,(P k).queries)=∑k∈Finset.range T,q := by
      apply Finset.sum_congr rfl
      intro k hk
      exact h k (Finset.mem_range.mp hk)
    _=T*q := by simp

 theorem run_sequence {n : ℕ} {W : Type*} [Fintype W]
    (P : ℕ→BitUnitaryWord n W) (T : ℕ) (x : Cube n)
    (v : ValueState (Fin n) (ZMod 2) W) :
    (sequence P T).run x v=
      flaggedEvolution (fun k=>((P k).operator x).toLinearMap) v T := by
  induction T with
  | zero=>rw [sequence,run_free];rfl
  | succ T ih=>
    rw [sequence,run_andThen,ih]
    exact (operator_apply (P T) x _).symm

#print axioms sequence_queries
#print axioms sequence_queries_uniform
#print axioms run_sequence
end BitUnitaryWord
end AiMath.Quantum.Hamming
