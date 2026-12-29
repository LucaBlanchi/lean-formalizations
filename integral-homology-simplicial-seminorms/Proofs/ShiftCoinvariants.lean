module

public import Proofs.ShiftLattice

@[expose] public section

namespace ZeroSeminorm.Polar

open Words Encoding Filter Topology

variable {A : Type} [AddCommGroup A]

def multiple (m : ℕ) (v : Form) : Form :=
  ((List.range m).flatMap (fun _ => v.1),(List.range m).flatMap (fun _ => v.2))

theorem multiple_eq (g : ℕ → A) (v : Form) (m : ℕ) :
    evaluate g (multiple m v) = m • evaluate g v := by
  have E (l : List ℕ) :
      (((List.range m).flatMap (fun _ => l)).map g).sum = m • (l.map g).sum := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ,ih,succ_nsmul]
  rw [evaluate,multiple]
  exact (congrArg₂ (· - ·) (E _) (E _)).trans (smul_sub _ _ _).symm

theorem finite_order (g : ℕ → A) (b : Form → ℕ → Fraction) (r : Form → ℕ → Bool)
    (hr : ∀ v, evaluate g v = 0 ↔ ∃ k, r v k = true) (v : Form) :
    (∃ F, derivative (arrange b r) v F) ↔ ∃ k : ℤ, k ≠ 0 ∧ k • evaluate g v = 0 := by
  refine ⟨fun ⟨_,hf⟩ => forced g b r (fun _ t h => (hr _).mpr ⟨t,h⟩) v hf,?_⟩
  rintro ⟨k,hk,e⟩
  have H : evaluate g (multiple k.natAbs v) = 0 := by
    rw [multiple_eq,← natCast_zsmul]
    rcases Int.natAbs_eq k with h|h
    · exact (show (k.natAbs:ℤ) = k from h.symm) ▸ e
    · rw [show (k.natAbs:ℤ) = -k from by omega,
        neg_smul,e,neg_zero]
  obtain ⟨t,ht⟩ := (hr _).mp H
  obtain ⟨j,hj⟩ := jump b r _ t ht
  refine ⟨fun x => height x 0 j / (k.natAbs:ℤ),?_,?_⟩
  · exact ((continuous_of_discreteTopology (f:=fun a : ℤ => a / (k.natAbs:ℤ))).comp
      (continuous_height 0 j)).continuousOn
  intro x hx
  have R := hj x hx 0
  rw [multiple_eq,nsmul_eq_mul] at R
  change height x (0+1) j / (k.natAbs:ℤ) - height x 0 j / (k.natAbs:ℤ) = _
  rw [(sub_eq_iff_eq_add'.mp R),Int.add_mul_ediv_left _ _
    (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)),add_sub_cancel_left]

def difference (v w : Form) : Form := (v.1 ++ w.2,v.2 ++ w.1)

theorem difference_eq (g : ℕ → A) (v w : Form) :
    evaluate g (difference v w) = evaluate g v - evaluate g w := by
  simp only [difference,evaluate,List.map_append,List.sum_append]
  abel

/-- Purity in the group of integral coinvariants. A multiple relation is
visible exactly when the original group admits it modulo its torsion. -/
theorem faithful_modulo (g : ℕ → A) (b : Form → ℕ → Fraction) (r : Form → ℕ → Bool)
    (hr : ∀ v, evaluate g v = 0 ↔ ∃ k, r v k = true)
    (gen : (∀ x : A, ∃ u : Form, ∃ d : ℤ, d ≠ 0 ∧ d • (x - evaluate g u) = 0)) (v : Form) (m : ℕ) :
    divisible (arrange b r) v m ↔
      ∃ a : A, ∃ k : ℤ, k ≠ 0 ∧ k • (evaluate g v - m • a) = 0 := by
  refine ⟨forced_modulo g b r (fun _ t h => (hr _).mpr ⟨t,h⟩) v m,?_⟩
  rintro ⟨a,k,hk,e⟩
  obtain ⟨u,d,hd,hd'⟩ := gen a
  have E : (d*k) • (evaluate g v - m • evaluate g u) = 0 := by
    rw [show evaluate g v - m • evaluate g u =
        evaluate g v - m • a + m • (a - evaluate g u) by
          rw [smul_sub];abel,smul_add,mul_smul,e,smul_zero,zero_add,mul_comm,
        mul_smul,smul_comm d m,hd',smul_zero,smul_zero]
  obtain ⟨F,c,hf⟩ := (finite_order g b r hr (difference v (multiple m u))).mpr
    ⟨d*k,mul_ne_zero hd hk,by rw [difference_eq,multiple_eq,E]⟩
  refine ⟨F,c,fun x hx => ?_⟩
  rw [hf _ hx,difference_eq,multiple_eq,nsmul_eq_mul,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (dvd_mul_right _ _)

theorem stages (g : ℕ → A) (hr : CE (fun v => evaluate g v = 0)) :
    ∃ r : Form → ℕ → Bool, Primrec₂ r ∧ ∀ v, evaluate g v = 0 ↔ ∃ t, r v t = true := by
  classical
  obtain ⟨T,_,q,hq,e⟩ := hr
  obtain ⟨t,_⟩ := (e ([],[])).mp (by simp [evaluate])
  let : Inhabited T := ⟨t⟩
  let d (n : ℕ) : T := (Encodable.decode n).getD default
  have pd : Primrec d := Primrec.option_getD_default.comp Primrec.decode
  refine ⟨fun v n => decide (q (v,d n)), Primrec₂.mk
    (hq.decide.comp (Primrec.fst.pair (pd.comp Primrec.snd))),?_⟩
  intro v
  refine (e v).trans ⟨fun ⟨a,h⟩ => ⟨Encodable.encode a,?_⟩,
    fun ⟨n,h⟩ => ⟨d n,of_decide_eq_true h⟩⟩
  simpa only [d,Encodable.encodek,Option.getD_some,decide_eq_true_eq] using h

/-- Lemma 13.1 with faithfulness on the torsion-free quotient. -/
theorem faithful (N : AddGroupSeminorm A) (g : ℕ → A)
    (hom : ∀ (k : ℤ) a, N (k • a) = |(k:ℝ)| * N a)
    (hr : CE (fun v => evaluate g v = 0)) (b : Form → ℕ → Fraction)
    (hb : limits N g b) :
    ∃ r : Form → ℕ → Bool, Primrec₂ r ∧
      ∀ v : Form, IsGreatest ((fun y => evaluate y v) '' encoded (arrange b r)) (N (evaluate g v)) ∧
       ((∃ F, derivative (arrange b r) v F) ↔ ∃ k : ℤ, k ≠ 0 ∧ k • evaluate g v = 0) ∧
       ((∀ x : A, ∃ u : Form, ∃ d : ℤ, d ≠ 0 ∧ d • (x - evaluate g u) = 0) →
        ∀ m : ℕ, divisible (arrange b r) v m ↔
         ∃ a : A, ∃ k : ℤ, k ≠ 0 ∧ k • (evaluate g v - m • a) = 0) := by
  obtain ⟨r,rp,hs⟩ := stages g hr
  exact ⟨r,rp,fun v => ⟨gauge N g b r hom hb (fun w t h =>
    by rw [(hs w).mpr ⟨t,h⟩,map_zero]) v,finite_order g b r hs v,fun h => faithful_modulo g b r hs h v⟩⟩

end ZeroSeminorm.Polar
