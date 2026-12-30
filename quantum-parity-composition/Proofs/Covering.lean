module

public import Proofs.ParallelBounds
import Mathlib.Tactic.Linarith

/-! Exact costs in terms of the covering radius, including the trivial code. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Code
open Finset
open scoped Classical symmDiff

variable {A : Type} [Fintype A] [DecidableEq A] {r : ℕ} {D : Finset (Finset A)}

def distance (D : Finset (Finset A)) (s : Finset A) :=
  sInf {j : ℕ | ∃ u ∈ D,#(u ∆ s) = j}

def radius (D : Finset (Finset A)) := univ.sup (distance D)

omit [Fintype A] in
theorem nearest (h : lin D) (s : Finset A) :
    ∃ u ∈ D,#(u ∆ s) = distance D s :=
  Nat.sInf_mem (s:={j : ℕ | ∃ u ∈ D,#(u ∆ s) = j}) ⟨_,∅,h.1,rfl⟩

theorem complementary (s u : Finset A) : #(u ∆ sᶜ) + #(u ∆ s) = Fintype.card A := by
  have e : u ∆ sᶜ = (u ∆ s)ᶜ := by
    ext x;by_cases hu : x ∈ u <;>by_cases hs : x ∈ s <;>simp [mem_symmDiff,hu,hs]
  rw [e,card_compl,Nat.sub_add_cancel (card_le_univ _)]

theorem full_coset (h : lin D) :
    missing D r = 0 ↔ Fintype.card A - radius D ≤ r := by
  constructor
  · intro hm
    obtain ⟨s,e⟩ := missing_attained D r
    obtain ⟨u,hu,he⟩ := nearest h sᶜ
    have le : #(u ∆ s) ≤ r := by
      by_contra! h
      have hh := card_pos.mpr (show {u ∈ D | r < #(u ∆ s)}.Nonempty from
        ⟨u,mem_filter.mpr ⟨hu,h⟩⟩)
      omega
    have upper : distance D sᶜ ≤ radius D := Finset.le_sup (f:=distance D) (mem_univ _)
    have := complementary s u
    omega
  intro hr
  obtain ⟨s,_,hs⟩ := exists_mem_eq_sup univ univ_nonempty (distance D)
  have he : {u ∈ D | r < #(u ∆ sᶜ)} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hu,hh⟩ := mem_filter.mp hu
    have hu' : distance D s ≤ #(u ∆ s) :=
      Nat.sInf_le (s:={j : ℕ | ∃ u ∈ D,#(u ∆ s) = j}) ⟨_,hu,rfl⟩
    have := complementary s u
    unfold radius at hr
    omega
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le
    (s:={m : ℕ | ∃ z : Finset A,#{u ∈ D | r < #(u ∆ z)} = m}) ⟨sᶜ,by rw [he,card_empty]⟩)

theorem exact_models (h : lin D) (r : ℕ) :
    (parallel (test D) 0 r ↔ Fintype.card A - radius D ≤ r) ∧
    (decision (test D) 0 r ↔ Fintype.card A - radius D ≤ r) ∧
    (sos (test D) r ↔ Fintype.card A - radius D ≤ r) := by
  obtain ⟨hp,hm,s,hs⟩ := access h r
  let f := test D
  have a : Fintype.card A - radius D ≤ r → parallel f 0 r := by
    intro hr
    have hu := parallel_cosine h s hs hp
    rw [(full_coset h).mpr hr,Nat.sub_zero,sub_self] at hu
    simpa using hu
  have b : sos f r → Fintype.card A - radius D ≤ r := by
    intro hb
    obtain ⟨I,_,v,hv,he⟩ := hb true
    have hl := leakage (ε:=0) h hm (Nat.sub_le _ _) v hv
      (fun x hx => by rw [he];simp [f,hx]) (fun x hx => by rw [he];simp [f,hx])
    simp only [sub_zero,mul_one,mul_zero] at hl
    have ht : (#D:ℝ) ≤ (#D-missing D r:ℕ) := sub_nonpos.mp hl
    have h' : #D ≤ #D-missing D r := by exact_mod_cast ht
    exact (full_coset h).mp (by omega)
  have c : decision f 0 r → sos f r := fun hd => relaxed.exact.mp hd.relaxed
  exact ⟨⟨fun h => b (c h.decision),a⟩,⟨fun h => b (c h),fun h => (a h).decision⟩,
    b,fun h => c (a h).decision⟩

theorem common_cost (h : lin D) :
    let k := Fintype.card A - radius D
    sosCost (test D) = k ∧ Q (test D) 0 = k ∧ parallelCost (test D) = k := by
  have eq {p : ℕ → Prop} {k : ℕ} (e : ∀ r,p r ↔ k ≤ r) : sInf {r | p r} = k :=
    le_antisymm (Nat.sInf_le ((e k).mpr le_rfl))
      (le_csInf ⟨k,(e k).mpr le_rfl⟩ fun r h => (e r).mp h)
  exact ⟨eq (fun r => (exact_models h r).2.2),eq (fun r => (exact_models h r).2.1),
    eq (fun r => (exact_models h r).1)⟩

end ParityComposition.Code
