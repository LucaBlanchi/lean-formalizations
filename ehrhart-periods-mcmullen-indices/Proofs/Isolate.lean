module

public import Proofs.Filter

/-! Correct the lower order terms after realizing each leading coefficient.
Lists remain nonempty and contain a cap of the requested maximum degree. -/

@[expose] public section
namespace EhrhartCaps
variable {a i j r d : ℕ} {F G : Series} {f : ℕ → ℚ}

theorem correct_lower (ha : 0 < a) (hi : i < d)
    (ih : ∀ k < i, ∀ T, Span a (d-k) T → Isolate a d k (mon a k T))
    (hf : Isolate a d i f) (u j : ℕ) (hij : u+j ≤ i) (h : Span a (d-(u+j)) F) :
    Isolate a d i (f + mon a (u+j) F - W a u j F) := by
  induction j generalizing f u F with
  | zero => simpa [W_zero ha] using hf
  | succ j rec =>
    rw [W_next]
    have p := rec hf (u+1) (by omega) (F:=F) (by rwa [show u+1+j = u+(j+1) by omega])
    have e : Span a (d-(u+j)) (F+2*E F) := by
      convert (h.mono_rank (Nat.le_succ _)).add (h.diff ha).twice using 1
      omega
    have q := p.add (j:=u+j) (by omega) (ih _ (by omega) _ e.neg)
    have l := rec q u (by omega) e
    rw [mon_neg,show u+1+j = u+(j+1) by omega] at l
    convert l using 1
    abel

theorem leading (ha : 0 < a) (hi : i < d)
    (ih : ∀ k < i, ∀ T, Span a (d-k) T → Isolate a d k (mon a k T))
    (h : Realizes a (d-i) F) : Isolate a d i (mon a i F) := by
  induction h with
  | cone c hc =>
    have h : Isolate a d i (W a 0 i (gen a c)) := by
      rw [W_count ha]
      refine ⟨[⟨i,c⟩],?_,⟨⟨i,c⟩,by simp,rfl⟩,?_⟩
      · simp; omega
      · have e : total a [⟨i,c⟩] = (Cap.mk i c).count a := by ext; simp [total]
        rw [e,sub_self];exact IsPolynomial.zero
    simpa using correct_lower ha hi ih h 0 i (by omega) (F:=gen a c) (by
      simpa only [zero_add,hc] using Span.cone a c)
  | add _ _ p q => rw [mon_add]; exact p.add le_rfl q
  | adjust _ he h p => exact p.congr (mon_adjust i ha he h)

theorem isolate_span (ha : 0 < a) (hi : i + 2 ≤ d) (h : Span a (d-i) F) :
    Isolate a d i (mon a i F) := by
  induction i using Nat.strong_induction_on generalizing F with
  | h i ih =>
    exact leading ha (by omega) (fun k hk T he => ih k hk (by omega) he)
      (Realizes.of_span ha (by omega) h).1

theorem isolate_period (ha : 0 < a) (hi : i < d) :
    Isolate a d i (fun n => -((n:ℚ)^i * Int.fract ((n:ℚ)/(a+1)))) := by
  have h : Realizes a (d-i) H := by
    by_cases h : d-i = 1
    · rw [h];exact .cone .ray rfl
    exact (Realizes.of_span ha (r:=d-i) (by omega) (Span.low (by omega))).1
  exact (leading ha hi (fun _ _ _ hf => isolate_span ha (by omega) hf) h).congr (mon_H ha i)

theorem isolate_null (ha : 0 < a) (hi : i + 2 ≤ d) : Isolate a d i 0 := by
  have h := Span.low (a:=a) (r:=d-i) (by omega)
  simpa [mon_neg] using (isolate_span ha hi h).add le_rfl (isolate_span ha hi h.neg)

end EhrhartCaps
