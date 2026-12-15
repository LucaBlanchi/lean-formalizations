module

public import Matrices.AdelicAdditiveUpperConj
public import Matrices.AdelicAdditiveOffsetAdelic

@[expose] public section

namespace Matrices.Prescribed
open Matrix
noncomputable section

variable {K : Type*} [CommRing K] {n h : ℕ} {m : Fin (n+h+2) → ℕ}

theorem window_shear_ring (M : BlockFamily m K)
    (v : ∀ i : Fin (n+1), Matrix (Fin (m (windowL h i))) (Fin (m (windowR h i))) K)
    (hv : ∀ i,v i * M (windowR h i) (windowR h i) = M (windowL h i) (windowL h i) * v i) :
    ∃ V : BlockFamily m K, (∀ i j,j < i → V i j = 0) ∧ (∀ i,V i i = 1) ∧
      CentralShear V M (h+2) ∧ ∀ i,V (windowL h i) (windowR h i) = v i := by
  have hh (i j : Fin (n+h+2)) :
      ∃ W : Matrix (Fin (m i)) (Fin (m j)) K,
        (j < i → W = 0) ∧ (i = j → W = blockOne m K i j) ∧
        (i < j → j.val+1 ≠ i.val+(h+2) → W = 0) ∧ (i < j → W*M j j = M i i*W) ∧
        ∀ x : Fin (n+1), windowL h x = i → windowR h x = j → HEq W (v x) := by
    by_cases h₀ : ∃ x : Fin (n+1),windowL h x = i ∧ windowR h x = j
    · obtain ⟨x,rfl,rfl⟩ := h₀
      have he : windowL h x < windowR h x := by simp [windowL,windowR]
      refine ⟨v x,fun h => False.elim (he.not_ge h.le),fun h => False.elim (he.ne h),
        fun _ h => False.elim (h (by simp [windowL,windowR];omega)),fun _ => hv x,?_⟩
      intro y hy _
      have : y = x := Fin.ext (congrArg (fun z : Fin (n+h+2) => z.val) hy)
      subst y
      rfl
    by_cases he : i = j
    · subst j
      refine ⟨blockOne m K i i,fun h => False.elim (lt_irrefl _ h),fun _ => rfl,
        fun h => False.elim (lt_irrefl _ h),fun h => False.elim (lt_irrefl _ h),?_⟩
      exact fun x hx hy => False.elim (h₀ ⟨x,hx,hy⟩)
    exact ⟨0,fun _ => rfl,fun h => False.elim (he h),fun _ _ => rfl,fun _ => by simp,
      fun x hx hy => False.elim (h₀ ⟨x,hx,hy⟩)⟩
  choose V hV using hh
  exact ⟨V,fun i j => (hV i j).1,fun i => ((hV i i).2.1 rfl).trans (blockOne_diag _ _ _),
    ⟨by omega,fun i j => (hV i j).2.2.1,fun i j => (hV i j).2.2.2.1⟩,
    fun i => eq_of_heq ((hV _ _).2.2.2.2 i rfl rfl)⟩

theorem adjacent_conjugate {r : ℕ} {m : Fin r → ℕ} (M : BlockFamily m K) (u : blockUnipotent m K)
    (hM : ∀ i j, j < i → M i j = 0) (i j : Fin r) (hij : j.val = i.val+1)
    (Z : Matrix (Fin (m i)) (Fin (m j)) K)
    (hz : ∃ P : Matrix (Fin (m i)) (Fin (m j)) K, M i j = Z + P * M j j - M i i * P) :
    ∃ Q : Matrix (Fin (m i)) (Fin (m j)) K, upperConj M u i j = Z + Q * M j j - M i i * Q := by
  obtain ⟨P,hP⟩ := hz
  have he : Finset.Ioo i j = ∅ := by
    ext x
    simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
    omega
  refine ⟨P + unpackBlock (u⁻¹).val.val i j,?_⟩
  rw [(upperConj_recurs M u hM).upper i j (by omega),hP,blockShift,he,Finset.sum_empty,
    Matrix.add_mul,Matrix.mul_add]
  abel

theorem simultaneous_offset {F : Type*} [Field F] (φ : F →+* K)
    (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) F)
    (Z : ∀ i j, Matrix (Fin (m i)) (Fin (m j)) F)
    (hZ : ∀ i, Z i i = B i)
    (hs : ∀ i : Fin n, OffsetStep (B (windowL h i.castSucc)) (B (windowL h i.succ))
      (B (windowR h i.castSucc)) (B (windowR h i.succ))
      (Z (windowL h i.castSucc) (windowL h i.succ)) (Z (windowR h i.castSucc) (windowR h i.succ)))
    (X : ∀ i : Fin n, Matrix (Fin (m (windowL h i.castSucc))) (Fin (m (windowR h i.succ))) K) :
    ∃ V : blockUnipotent m K, ∀ (M : BlockFamily m K) (u : blockUnipotent m K),
      (∀ i j, j < i → M i j = 0) →
      (∀ i, M i i = (B i).map φ) →
      (∀ i j : Fin (n+h+2), j.val=i.val+1 →
        ∃ P : Matrix (Fin (m i)) (Fin (m j)) K, M i j = (Z i j).map φ + P * M j j - M i i * P) →
      (∀ i j : Fin (n+h+2), i ≤ j → j.val - i.val < h+2 →
        upperConj M (u*V) i j = upperConj M u i j) ∧
      ∃ w : ∀ i : Fin n, Matrix (Fin (m (windowL h i.castSucc))) (Fin (m (windowR h i.succ))) K,
        ∀ i : Fin n, upperConj M (u*V) (windowL h i.castSucc) (windowR h i.succ) =
          upperConj M u (windowL h i.castSucc) (windowR h i.succ) + X i +
            (w i * (B (windowR h i.succ)).map φ - (B (windowL h i.castSucc)).map φ * w i) := by
  obtain ⟨v,hv,hw⟩ := offset_all_adelic φ (m ∘ windowL h) (m ∘ windowR h)
    (fun i => B (windowL h i)) (fun i => B (windowR h i))
    (fun i => Z (windowL h i.castSucc) (windowL h i.succ))
    (fun i => Z (windowR h i.castSucc) (windowR h i.succ)) hs X
  obtain ⟨A,hA,h1,s,ha⟩ := window_shear_ring (h:=h) (m:=m) (fun i j => (Z i j).map φ) v
    (by intro i; rw [hZ,hZ]; exact hv i)
  let V : blockUnipotent m K := ⟨Matrix.GeneralLinearGroup.mk'' (flattenBlock A)
    (by rw [flattenBlock_unit_det hA h1]; exact isUnit_one),hA,h1⟩
  refine ⟨V⁻¹,?_⟩
  intro M u hM hd hz
  have hc : CentralShear A (upperConj M u) (h+2) := by
    refine ⟨s.ge,s.supp,?_⟩
    intro i j hij
    rw [(upperConj_recurs M u hM).diag,(upperConj_recurs M u hM).diag,hd,hd,← hZ,← hZ]
    exact s.comm i j hij
  have hr : BlockRecurs A (upperConj M u) (upperConj M (u*V⁻¹)) := by
    rw [upperConj_mul]
    have hr' := upperConj_recurs (upperConj M u) V⁻¹ (upperConj_upper M u hM)
    rw [inv_inv] at hr'
    exact hr'
  refine ⟨hc.below hr,?_⟩
  have hq (i j : Fin (n+h+2)) (hij : j.val = i.val+1) :=
    adjacent_conjugate M u hM i j hij _ (hz i j hij)
  simp_rw [hd] at hq
  choose P hP using fun i : Fin n => hq (windowL h i.castSucc) (windowL h i.succ) rfl
  choose Q hQ using fun i : Fin n => hq (windowR h i.castSucc) (windowR h i.succ) (by simp [windowR]; omega)
  obtain ⟨w,he⟩ := hw P Q
  refine ⟨fun i => -w i,?_⟩
  intro i
  have hdif := hc.change hr (windowL h i.castSucc) (windowR h i.succ)
    (windowL h i.succ) (windowR h i.castSucc) (by simp [windowL,windowR]; omega)
    rfl (by simp [windowR]; omega)
  rw [ha,ha,hQ,hP] at hdif
  rw [sub_eq_iff_eq_add.mp hdif,← he i,Matrix.neg_mul,Matrix.mul_neg]
  have aux (p q w z : Matrix (Fin (m (windowL h i.castSucc))) (Fin (m (windowR h i.succ))) K) : p+q=q+(p+(w-z))+(-w- -z) := by abel
  apply aux

end
end Matrices.Prescribed
