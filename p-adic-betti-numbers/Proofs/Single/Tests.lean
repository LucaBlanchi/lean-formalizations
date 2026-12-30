module

public import Proofs.Single.Wire

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K X I D T : Type} [Group Q] [Field K] [Fintype Q] [Group D]

variable (P : Panel Q X I) (ρ : T → D) (keep : I → Prop) (f : D × Q → K)

abbrev Checks (S : Set (Expr X T)) (Q I : Type) := Unit ⊕ S ⊕ Option I × T ⊕ I × Q
variable [Fintype X] [Fintype I] (S : Set (Expr X T))

def check : Checks S Q I → C T Q I
  | .inl _ => .sub (times (Nat.card Q) atom) (rebuild P)
  | .inr (.inl e) => wire P e.val
  | .inr (.inr (.inl (i,t))) => .sub (.shift (.inl t) (out P i)) (out P i)
  | .inr (.inr (.inr (i,q))) => .sub (.shift (.inr (.inr (i,q))) (out P (some i))) (out P (some i))

def survives (keep : I → Prop) : Option I → Prop
  | none => True
  | some i => keep i

def compatible :=
  (∀ d, (fun q => f (d,q)) = P.assemble (fun x => main P f x d) (fun i => side P f i d)) ∧
  (∀ q, (fun x d => main P f x d q) ∈ Expr.sol S (Expr.trans K ρ)) ∧
  (∀ i d, side P f i d = side P f i 1) ∧
  (∀ i, ¬survives keep i → side P f i 1 = 0)

omit [Fintype X] [Fintype I] in
theorem same (hρ : Function.Surjective (FreeGroup.lift ρ)) (i : Option I)
    (h : ∀ t d, side P f i (d*ρ t) = side P f i d) (d : D) : side P f i d = side P f i 1 := by
  obtain ⟨x,rfl⟩ := hρ d
  suffices hh : ∀ y, side P f i (y*FreeGroup.lift ρ x) = side P f i y by simpa using hh 1
  induction x using FreeGroup.induction_on with
  | one => simp
  | of t => intro y; rw [FreeGroup.lift_apply_of,h]
  | inv_of t ht => intro y; rw [map_inv]; simpa using (ht (y*(FreeGroup.lift ρ (FreeGroup.of t))⁻¹)).symm
  | mul a b ha hb => intro y; rw [map_mul,← mul_assoc,hb,ha]

variable [NeZero (Nat.card Q : K)]

omit [Fintype X] [Fintype I] in
theorem side_zero (i : I) (h : ∀ q : Q, rot K q (side P f (some i) 1) = side P f (some i) 1) :
    side P f (some i) 1 = 0 := by
  have he : Fixed (P.side i).coarse (side P f (some i) 1) :=
    fun x t _ => congrFun (h t) x
  exact (mean_fixed he).symm.trans ((P.side i).coarse_zero _)

omit [Fintype X] [Fintype I] in
theorem run_hold (i : Option I) (t : T) (d : D) :
    run ρ keep f (.shift (.inl t) (out P i)) d =
      (Nat.card Q : K) • side P f i (d*ρ t) := by
  rw [← run_out P ρ keep]; ext; simp [run,Expr.eval,Expr.trans,mark]

omit [Fintype X] [Fintype I] in
theorem run_gate (i : I) (u : Q) (d : D) :
    run ρ keep f (.shift (.inr (.inr (i,u))) (out P (some i))) d =
      (Nat.card Q : K) • rot K (if keep i then 1 else u) (side P f (some i) d) := by
  rw [← map_smul,← run_out P ρ keep]
  ext; simp [run,Expr.eval,Expr.trans,mark]

theorem check_iff (hρ : Function.Surjective (FreeGroup.lift ρ)) :
    (∀ i d, run ρ keep f (check P S i) d = 0) ↔ compatible P ρ keep f S := by
  have hin := smul_right_injective (Q → K) (NeZero.ne (Nat.card Q : K))
  constructor
  · intro h
    have hg (i : I) (q : Q) (d : D) := h (.inr (.inr (.inr (i,q)))) d
    refine ⟨fun d => ?_,fun q e he => ?_,fun i => same P ρ f hρ i ?_,?_⟩
    · have he := h (.inl ()) d
      rw [check,run_sub,run_times,run_rebuild,sub_eq_zero] at he
      exact hin he
    · ext d
      have hh := congrFun (h (.inr (.inl ⟨e,he⟩)) d) q
      rw [check,run_wire,Pi.zero_apply] at hh
      exact (mul_eq_zero.mp hh).resolve_left (NeZero.ne _)
    · intro t d
      have he := h (.inr (.inr (.inl (i,t)))) d
      rw [check,run_sub,run_hold,run_out,sub_eq_zero] at he
      exact hin he
    rintro (_|i) hi
    · exact (hi trivial).elim
    apply side_zero
    intro q
    have he := hg i q 1
    change ¬keep i at hi
    rw [check,run_sub,run_gate,run_out,sub_eq_zero] at he
    simpa [hi] using hin he
  rintro ⟨hu,hm,hc,hg⟩ (_|e|⟨i,t⟩|⟨i,q⟩) d
  · rw [check,run_sub,run_times,run_rebuild,sub_eq_zero]
    exact congrArg ((Nat.card Q : K) • ·) (hu d)
  · ext q
    rw [check,run_wire,hm q e.val e.property,Pi.zero_apply,mul_zero,Pi.zero_apply]
  · rw [check,run_sub,run_hold,run_out,hc i (d*ρ t),hc i d,sub_self]
  rw [check,run_sub,run_gate,run_out,hc (some i) d]
  by_cases hh : keep i
  · simp [hh]
  simp [hh,hg (some i) hh]

end PadicBetti.Single
