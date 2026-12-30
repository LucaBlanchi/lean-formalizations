module
public import Proofs.Pairs

@[expose] public section
noncomputable section
namespace RadicalPC.Size
open MvPolynomial Finset Substitution

variable {m k : ℕ} {pcr : Bool} {K : Type} [Field K]
variable (w : Slot m → Sample)

def offset (K : Type) [Field K] (pcr : Bool) (i : Fin m) :=
  ∑ j : Fin m, bit K pcr (w (i,j,()))

def shifted (K : Type) [Field K] (pcr : Bool) :=
  withBool (Fin m) Unit (offset w K pcr) (squareSystem K m)

theorem row_single (i j : Fin m) :
    rowExp Unit i j = Finsupp.single (i,j,()) 1 := by
  ext ⟨a,b,c⟩
  simp [rowExp,row,Finsupp.indicator_apply,Finsupp.single_apply,eq_comm]

theorem image_sum (i : Fin m) :
    aeval (imageLit K w) (pairSum K pcr i) =
      substBlocks (Fin m) Unit (offset w K pcr) (X i) := by
  rw [pairSum,map_sum,subst_X,offset,map_sum,blockSum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [row_single]
  change _ = _ + X (i,j,())
  rw [Fintype.sum_bool,map_add,aeval_X,aeval_X]
  simp only [imageLit,posLit,Bool.false_eq_true,↓reduceIte,raw]
  rcases Bool.eq_false_or_eq_true (w (i,j,())).1 with h|h <;> simp [h,add_comm]

theorem image_bound (i : Fin m) :
    (aeval (imageLit K w) (pairSum K pcr i)).totalDegree ≤ 1 := by
  rw [image_sum,subst_X]
  apply (totalDegree_add ..).trans
  exact max_le (by simp) (by simpa using block_bound (J := Fin m) (T := Unit) (K := K) i)

theorem image_axiom (hk : 2 ≤ k) (P : MvPolynomial (Var m pcr) K) (hp : P ∈ inputs K m pcr) :
    Derives (shifted w K pcr) false k (aeval (imageLit K w) P) := by
  have hb : ∀ i, Derives (shifted w K pcr) false k (X i ^ 2 - X i) :=
    fun i => .input (.inr ⟨i,rfl⟩) ((bool_degree i 2 (by decide)).trans hk)
  rcases hp with ⟨i,rfl⟩|⟨i,hi,rfl⟩|⟨i,rfl⟩|rfl
  · rw [map_sub,map_pow,aeval_X]
    rcases literal_cases K w i with h|h|h|h <;> rw [h]
    · simp; exact .zero
    · simp; exact .zero
    · exact hb _
    · convert hb i.1 using 1; ring
  · rw [map_sub,map_add,map_one,aeval_X,aeval_X]
    simp [imageLit,posLit,hi]
    exact .zero
  · rw [map_pow]
    apply Derives.input
    · exact .inl ⟨_,.inl ⟨i,rfl⟩,by rw [map_pow,image_sum]⟩
    rw [deg_square]
    exact (Nat.mul_le_mul_left 2 (image_bound w i)).trans hk
  · rw [map_sub,map_one,map_sum]
    apply Derives.input
    · exact .inl ⟨_,.inr rfl,by simp only [map_sub,map_one,map_sum,image_sum]⟩
    apply (totalDegree_sub ..).trans
    exact max_le ((totalDegree_finsetSum_le fun i _ => image_bound w i).trans (by omega)) (by simp)

theorem shifted_hard [CharZero K] (hk : 2 ≤ k) (hm : 2*k ≤ m+1) :
    ¬Derives (shifted w K pcr) false k 1 := by
  have hs : Safe K k := fun n hn _ => Nat.cast_ne_zero.mpr hn.ne'
  have room : Enough K (Fin m) Unit k :=
    ⟨by simp, by simp [Long]; omega, by simpa⟩
  intro h
  have e := (transfer (offset w K pcr) k room 1 (F := squareSystem K m)
    (by simp)).mpr (by rw [map_one]; exact h)
  exact square_lower hm (by omega) hs (by simpa using e)

theorem size_lower [CharZero K] (hk : 2 ≤ k) (hm : 2*k ≤ m+1)
    {L : List (MvPolynomial (Var m pcr) K)} (hl : Valid (inputs K m pcr) false L) (one : 1 ∈ L) :
    4^k ≤ cost L * (if pcr then 3 else 2)^k := by
  classical
  by_contra! h
  have hk' : k ≤ Fintype.card (Slot m) := by
    simp [Slot]
    exact (show k ≤ m by omega).trans (Nat.le_mul_of_pos_left m (by omega))
  obtain ⟨v,hv⟩ := find_restriction Prod.fst allowed _ (@allowed_card m pcr) (terms L) k hk'
    (by simpa [Sample] using (lt_of_le_of_lt (Nat.mul_le_mul_right _ (terms_card L)) h))
  have hd : ∀ P ∈ L, (ml (aeval (imageLit K v) P)).totalDegree < k := by
    intro P hP
    apply restricted_degree Prod.fst _ (literal_vars v) _ (by omega)
    intro e he
    rcases hv e (terms_line hP he) with hsmall|⟨i,hi,hu⟩
    · exact .inl hsmall
    · exact .inr ⟨i,hi,kill v i hu⟩
  have e := simulate_lines _ (fun i => .inr ⟨i,rfl⟩) (literal_ml v)
    (image_axiom v hk) hl hd _ one
  rw [map_one,ml_one] at e
  exact shifted_hard v hk hm e

end RadicalPC.Size
