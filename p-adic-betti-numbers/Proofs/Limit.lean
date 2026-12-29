module

public import Proofs.Interlace
public import Proofs.Prescribe

@[expose] public noncomputable section

namespace PadicBetti

open Classical Filter Finset
open scoped Topology

variable {p : ℕ} [hp : Fact p.Prime] {A : ℕ → ℕ}

theorem tends_of_residues (f : ℕ → ℤ_[p]) (x : ℤ_[p])
    (h : ∀ n, PadicInt.toZModPow n (f n) = PadicInt.toZModPow n x) :
    Tendsto f atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt p hε
  refine eventually_atTop.mpr ⟨k,fun n hn => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hk
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    ← PadicInt.cast_toZModPow k n hn, h, PadicInt.cast_toZModPow k n hn, sub_self]

theorem digits_limit (hA : StrictMono A) (c : ℤ) (F : ℕ → Prop) :
    Tendsto (fun n => (trunc p A c F n : ℤ_[p])) atTop (𝓝 (digits p hA c F)) := by
  apply tends_of_residues
  intro n
  rw [map_intCast,digits_residue]

theorem common_limit (D m N : ℕ) (hD : 0 < D) (hm : 0 < m)
    (B C : ℤ_[p]) (hB : IsUnit B) (hC : IsUnit C) (z y : ℤ_[p]) :
    ∃ (u : ℕ) (w : Fin D → ℤ_[p]), u < p^N ∧ (∀ t, residue (w t) 1 = 1) ∧
      Tendsto (fun n => z + B * (u : ℤ_[p]) + (p : ℤ_[p])^N * C *
        (interlace D m w n : ℤ_[p])) atTop (𝓝 y) := by
  obtain ⟨u,w,hu,hw,he⟩ := common_value D m N hm B C hB hC z y
  refine ⟨u,w,hu,hw,tends_of_residues _ _ ?_⟩
  intro n
  have hn : n ≤ N+D*n := (Nat.le_mul_of_pos_left n hD).trans (Nat.le_add_left _ _)
  rw [← PadicInt.cast_toZModPow n _ hn, ← he, PadicInt.cast_toZModPow n _ hn]

omit hp in
theorem trunc_sum (p : ℕ) (A : ℕ → ℕ) (c : ℤ) (F : ℕ → Prop) (n : ℕ) :
    trunc p A c F n = ∑ i ∈ range n, if F i then c * (p : ℤ)^A i else 0 := by
  induction n with
  | zero => simp [trunc]
  | succ n ih => rw [trunc,ih,sum_range_succ]

omit hp in
theorem subseq_trunc (p : ℕ) {m : ℕ → ℕ} (hm : StrictMono m)
    (A : ℕ → ℕ) (c : ℤ) {F : ℕ → Prop} (h : ∀ k, F k → ∃ i, m i = k) (n : ℕ) :
    trunc p A c F (m n) = trunc p (fun i => A (m i)) c (fun i => F (m i)) n := by
  rw [trunc_sum, trunc_sum,← sum_filter,← sum_filter]
  symm
  apply sum_bij' (fun i _ => m i) (fun k _ => Function.invFun m k)
  · intro i hi
    rw [mem_filter,mem_range] at hi ⊢
    exact ⟨hm hi.1,hi.2⟩
  · intro k hk
    rw [mem_filter,mem_range] at hk ⊢
    obtain ⟨i,rfl⟩ := h k hk.2
    rw [Function.leftInverse_invFun hm.injective i]
    exact ⟨hm.lt_iff_lt.mp hk.1,hk.2⟩
  · exact fun i _ => Function.leftInverse_invFun hm.injective i
  · intro k hk
    obtain ⟨i,rfl⟩ := h k (mem_filter.mp hk).2
    rw [Function.leftInverse_invFun hm.injective i]
  · exact fun _ _ => rfl

theorem limit_subseq {m : ℕ → ℕ} (hm : StrictMono m) (hA : StrictMono A)
    (c : ℤ) {F : ℕ → Prop} (h : ∀ k, F k → ∃ i, m i = k) :
    Tendsto (fun n => (trunc p A c F n : ℤ_[p])) atTop
      (𝓝 (digits p (hA.comp hm) c (fun i => F (m i)))) := by
  have hh := digits_limit (p := p) hA c F
  have hs := hh.comp hm.tendsto_atTop
  simp only [Function.comp_def,subseq_trunc p hm A c h] at hs
  have e := tendsto_nhds_unique hs (digits_limit (p := p) (hA.comp hm) c (fun i => F (m i)))
  rw [← e]
  exact hh

/-- The nonconstant contribution in §5, summed over all depths. -/
def increments (s b D : ℕ) (c : ℤ) (w u v : ℤ_[p]) (q n : ℕ) : ℤ_[p] :=
  ∑ k ∈ range n, if s < k ∧ Accepts w u v q k then
      (c : ℤ_[p]) * (p : ℤ_[p])^(b+D*k) else 0

theorem characteristic_limit (S : Set ℕ) (z : ℤ) (s b D : ℕ) (hD : 0 < D)
    (c : ℤ) (hc : c ≠ 0) :
    ∃ (w u v B : ℤ_[p]) (y : ℕ → ℤ_[p]),
      residue w 1 = 1 ∧ residue u 1 = 1 ∧ residue v 1 = 1 ∧
      (∀ q : ℕ, GoodChar p q →
        Tendsto (fun n => B + increments s b D c w u v q n) atTop (𝓝 (y q))) ∧
      Outcome p S z y := by
  obtain ⟨m,w,u,v,B,hm,hP,hO⟩ := prescribe (p := p) S z s b D hD c hc
  refine ⟨w,u,v,B,_,hP.2.2.1,hP.2.2.2.1,hP.2.2.2.2.1,?_,hO⟩
  intro q hq
  let F (k : ℕ) := s < k ∧ Accepts w u v q k
  have he (k : ℕ) (hk : F k) : ∃ i, m i = k := by
    obtain ⟨i,hi,_⟩ := (hP.2.2.2.2.2 q k hq (by have := hk.1; omega)).mp hk.2
    exact ⟨i,hi⟩
  have hA : StrictMono (fun k => b+D*k) := fun _ _ h =>
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h hD) _
  have h := limit_subseq (p := p) (fast_mono hm) hA c he
  have e : (fun i => F (m i)) = (fun i => Accepts w u v q (m i)) := by
    funext i
    exact propext (and_iff_right (lt_of_lt_of_le hP.2.1 ((fast_mono hm).monotone (Nat.zero_le i))))
  rw [e] at h
  have h' := (tendsto_const_nhds (x := B)).add h
  simpa only [increments,F,trunc_sum,Int.cast_sum,Int.cast_ite,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,Int.cast_zero] using h'

end PadicBetti
