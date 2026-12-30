module

public import Proofs.SurfaceFamily
public import Mathlib.Computability.Halting

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical

open Nat.Partrec.Code Denumerable Encodable Machine

def stops (n : ℕ) := (eval (ofNat Nat.Partrec.Code n) 0).Dom
def related (n m : ℕ) := n = m ∨ stops n ∧ stops m

lemma related_equiv : Equivalence related := by
  refine ⟨fun i => .inl rfl,?_,?_⟩
  · rintro i j (rfl | ⟨hi,hj⟩)
    · exact .inl rfl
    · exact .inr ⟨hj,hi⟩
  rintro i j k (rfl | ⟨hi,hj⟩) (rfl | ⟨hj',hk⟩)
  · exact .inl rfl
  · exact .inr ⟨hj',hk⟩
  · exact .inr ⟨hi,hj⟩
  · exact .inr ⟨hi,hk⟩

lemma related_re : REPred (fun p : ℕ × ℕ => related p.1 p.2) := by
  let f (i : ℕ) := eval (ofNat Nat.Partrec.Code i) 0
  have hf : Partrec f := eval_part.comp (Primrec.ofNat _).to_comp (.const _)
  have he : Primrec (fun p : ℕ × ℕ => p.1 == p.2) := Primrec.beq.comp .fst .snd
  have hg := (hf.comp (Computable.fst (β:=ℕ))).bind
    (g:=fun p _ => f p.2) ((hf.comp .snd).comp .fst).to₂
  apply (Partrec.cond he.to_comp (Computable.const 0).partrec hg).dom_re.of_eq
  rintro ⟨i,j⟩
  by_cases h : i = j
  · subst j; simp [related]
  · simp [related,h,stops,Part.bind,f,Part.assert]

lemma hard_class {E : ℕ → ℕ → Prop} (hu : Universal E) :
    ∃ k : ℕ, ¬ ComputablePred (E k) := by
  obtain ⟨r,hr,h⟩ := hu.2.2 related related_equiv related_re
  let z := encode Nat.Partrec.Code.zero
  have hz : stops z := by rw [stops,show z = _ from rfl,ofNat_encode]; trivial
  refine ⟨r z,fun hc => ComputablePred.halting_problem 0 ?_⟩
  obtain ⟨f,hf,he⟩ := ComputablePred.computable_iff.mp hc
  refine ComputablePred.computable_iff.mpr ⟨_,hf.comp (hr.to_comp.comp Computable.encode),?_⟩
  funext c
  apply propext
  have hh := h z (encode c)
  rw [he] at hh
  refine Iff.trans ?_ hh
  have he' : stops (encode c) ↔ (eval c 0).Dom := by rw [stops,ofNat_encode]
  rw [← he',related]
  exact ⟨fun h => .inr ⟨hz,h⟩,fun h => h.elim (fun h => h ▸ hz) And.right⟩

theorem surface : ∃ E, Universal E ∧ WordModel E ∧ Both E ∧
    ∃ k : ℕ, ¬ ComputablePred (E k) := by
  obtain ⟨E,hu,hw,hb⟩ := universal_both
  exact ⟨E,hu,hw,hb,hard_class hu⟩

end ProfiniteFibres.Surface
