module
public import Proofs.Lower
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Matrix Module

section
variable {X : Type} [Fintype X] [DecidableEq X] (K : Type*) [Field K]

def permRep : Perm X →* (Matrix X X K)ˣ := MonoidHom.toHomUnits Matrix.permMatrixHom

theorem permEntry (σ : Perm X) (i j : X) :
    (permRep K σ).val i j = if σ j = i then 1 else 0 := by
  change (if j ∈ (σ⁻¹).toPEquiv i then (1:K) else 0) = _
  simp [Equiv.toPEquiv_apply,← Equiv.eq_symm_apply σ,eq_comm]

theorem rankUpper (σ τ : Perm X) :
    ((permRep K σ).val - (permRep K τ).val).rank ≤ hammingDist σ τ := by
  let M := (permRep K σ).val - (permRep K τ).val
  let S := univ.filter (fun i => σ i ≠ τ i)
  let v : S → X → K := fun j => M.col j.val
  rw [Matrix.rank_eq_finrank_span_cols]
  have sub : Submodule.span K (Set.range M.col) ≤ Submodule.span K (Set.range v) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    by_cases h : σ i = τ i
    · have eq : M.col i = 0 := by
        ext j
        simp [M,Matrix.col,permEntry,h]
      rw [eq]
      exact zero_mem _
    · exact Submodule.subset_span ⟨⟨i,by simp [S,h]⟩,rfl⟩
  refine (Submodule.finrank_mono sub).trans ?_
  simpa only [Fintype.card_coe,S,hammingDist,Set.finrank] using (finrank_range_le_card (R := K) v)

-- Every moved coordinate occurs in the support of a basis column.
-- Each such column contains at most two coordinates, in any characteristic.
theorem rankLower (σ τ : Perm X) :
    hammingDist σ τ ≤ 2 * ((permRep K σ).val - (permRep K τ).val).rank := by
  let M := (permRep K σ).val - (permRep K τ).val
  obtain ⟨ι,f,hf,hs,hi⟩ := exists_linearIndependent' K M.col
  let _ := Fintype.ofInjective f hf
  have hr : M.rank = Fintype.card ι := by
    rw [Matrix.rank_eq_finrank_span_cols,← hs,finrank_span_eq_card hi]
  let g : ι → X := fun k => σ.symm (τ (f k))
  have sub : univ.filter (fun i => σ i ≠ τ i) ⊆ univ.image f ∪ univ.image g := by
    intro i h
    have ne := (mem_filter.mp h).2
    by_contra hn
    have hz : ∀ v ∈ Submodule.span K (Set.range (M.col ∘ f)), v (σ i) = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨k,rfl⟩ := hv
        have h1 : σ (f k) ≠ σ i := fun e => hn (mem_union_left _ (mem_image.mpr
          ⟨k,mem_univ _,σ.injective e⟩))
        have h2 : τ (f k) ≠ σ i := fun e => hn (mem_union_right _ (mem_image.mpr
          ⟨k,mem_univ _,by simp [g,e]⟩))
        simp [Function.comp,M,Matrix.col,permEntry,h1,h2]
      | zero => rfl
      | add x y _ _ hx hy => simp [hx,hy]
      | smul a x _ hx => simp [hx]
    rw [hs] at hz
    have hi0 := hz (M.col i) (Submodule.subset_span ⟨i,rfl⟩)
    simp [M,Matrix.col,permEntry,Ne.symm ne] at hi0
  change _ ≤ 2 * M.rank
  rw [hr,two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (card_univ.le)) (card_image_le.trans (card_univ.le))))

section
variable {G : Type*} [Group G]

/-- Stability obstruction usable with any bi-invariant distance. -/
theorem metricRepair (d : G → G → ℝ)
    (diag : ∀ a, d a a = 0)
    (sym : ∀ a b, d a b = d b a)
    (triangle : ∀ a b c, d a c ≤ d a b + d b c)
    (product : ∀ a b c e, d (a*b) (c*e) ≤ d a c + d b e)
    (A T C S : G) {q : ℤ} (h : S*C=C^q*S) (n : ℕ) :
    d (T^n*A*(T^n)⁻¹*A) (A*(T^n*A*(T^n)⁻¹)) ≤
      4*d A C + 4*n*d T S := by
  have invle (a b : G) : d a⁻¹ b⁻¹ ≤ d a b := by
    have e := product (a⁻¹*b) b⁻¹ (a⁻¹*a) b⁻¹
    rw [mul_inv_cancel_right,inv_mul_cancel,one_mul,diag,add_zero] at e
    rw [sym a b]
    exact e.trans (by simpa only [diag,zero_add,inv_mul_cancel] using product a⁻¹ b a⁻¹ a)
  have powle (a b : G) (m : ℕ) : d (a^m) (b^m) ≤ m*d a b := by
    induction m with
    | zero => simp [diag]
    | succ m ih =>
      rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
      exact (product _ _ _ _).trans (add_le_add ih le_rfl)
  have exactC (m : ℕ) : S^m * C * (S^m)⁻¹ = C^(q^m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have e : MulAut.conj S C = C^q := by rw [MulAut.conj_apply,h,mul_inv_cancel_right]
      calc
        _ = MulAut.conj S (S^m * C * (S^m)⁻¹) := by rw [MulAut.conj_apply,pow_succ']; group
        _ = _ := by rw [ih,map_zpow,e,← zpow_mul,pow_succ']
  have commute : S^n*C*(S^n)⁻¹*C = C*(S^n*C*(S^n)⁻¹) := by
    rw [exactC]; exact ((Commute.refl C).zpow_left _).eq
  have bound : d (T^n*A*(T^n)⁻¹) (S^n*C*(S^n)⁻¹) ≤ 2*n*d T S + d A C := by
    refine (product _ _ _ _).trans ?_
    linarith [product (T^n) A (S^n) C,powle T S n,invle (T^n) (S^n)]
  refine (triangle _ (S^n*C*(S^n)⁻¹*C) _).trans ?_
  have h₁ := product (T^n*A*(T^n)⁻¹) A (S^n*C*(S^n)⁻¹) C
  have h₂ := product A (T^n*A*(T^n)⁻¹) C (S^n*C*(S^n)⁻¹)
  rw [← commute,sym] at h₂
  linarith
end

variable {K}

def rankDist (A B : (Matrix X X K)ˣ) : ℝ :=
  ((A.val - B.val).rank : ℝ) / Fintype.card X

omit [DecidableEq X] in
theorem rankAdd (A B : Matrix X X K) : (A+B).rank ≤ A.rank+B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans ?_
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

theorem rankTri (A B C : (Matrix X X K)ˣ) :
    rankDist A C ≤ rankDist A B + rankDist B C := by
  unfold rankDist
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have t := rankAdd (A.val-B.val) (B.val-C.val)
  rw [sub_add_sub_cancel] at t
  exact Nat.cast_le.mpr t

theorem rankProduct (A B C D : (Matrix X X K)ˣ) :
    rankDist (A*B) (C*D) ≤ rankDist A C + rankDist B D := by
  unfold rankDist
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [Units.val_mul,Units.val_mul,show A.val * B.val - C.val * D.val =
      (A.val-C.val)*B.val+C.val*(B.val-D.val) by rw [sub_mul,mul_sub];abel]
  exact (rankAdd _ _).trans (Nat.add_le_add (Matrix.rank_mul_le_left _ _)
    (Matrix.rank_mul_le_right _ _))

theorem rankSymm (A B : (Matrix X X K)ˣ) : rankDist A B = rankDist B A := by
  have neg (M : Matrix X X K) : (-M).rank ≤ M.rank := by
    simpa using Matrix.rank_mul_le_right (-1 : Matrix X X K) M
  have eq : (A.val-B.val).rank = (B.val-A.val).rank :=
    le_antisymm (by simpa using neg (B.val-A.val)) (by simpa using neg (A.val-B.val))
  rw [rankDist,rankDist,eq]

end
variable {X : Type} [Fintype X] {K : Type*} [Field K]
open Classical

theorem rank_le (σ τ : Perm X) : rankDist (permRep K σ) (permRep K τ) ≤ dist σ τ := by
  unfold rankDist dist
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (rankUpper K σ τ)) (by positivity)


theorem le_rank (σ τ : Perm X) : dist σ τ ≤ 2 * rankDist (permRep K σ) (permRep K τ) := by
  unfold rankDist dist
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast rankLower K σ τ

open Real Filter Topology
variable (K)

/-- The supremal correction cost for invertible matrices in normalized rank
distance admits the lower constant log |q| / 8, over an arbitrary field. -/
theorem rankObstruction (q : ℤ) (hq : 2 ≤ q.natAbs) (b : ℝ) (hb : b < log q.natAbs/8) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
      (_ : DecidableEq Y) (A T : (Matrix Y Y K)ˣ),
      rankDist (T*A) (A^q*T) ≤ δ ∧
      ∀ C S : (Matrix Y Y K)ˣ, S*C = C^q*S →
        b ≤ log (1/δ) * (rankDist A C + rankDist T S) := by
  classical
  filter_upwards [lower_scale q.natAbs (2*b) (by exact_mod_cast hq) (by linarith)] with δ hh
  obtain ⟨n,hn,he,l,hb',pos⟩ := hh
  obtain ⟨Y,i,p,A,T,hle,m⟩ := finite q hq n hn he
  let f : Perm Y →* (Matrix Y Y K)ˣ := permRep K
  refine ⟨Y,i,p,inferInstance,f A,f T,?_,?_⟩
  · rw [← map_zpow,← map_mul,← map_mul]
    exact rank_le _ _ |>.trans (hle.trans l)
  intro C S h
  have large := le_rank (K := K) (conj A T n * A) (A * conj A T n)
  unfold error at m
  rw [m] at large
  change 1 ≤ 2 * rankDist (f _) (f _) at large
  simp only [conj,map_mul,map_inv,map_pow] at large
  have rep := metricRepair rankDist (fun a => by simp [rankDist]) rankSymm rankTri
    rankProduct (f A) (f T) C S h n
  have h1 : 0 ≤ rankDist (f A) C := by unfold rankDist; positivity
  have h2 : 0 ≤ rankDist (f T) S := by unfold rankDist; positivity
  have hx : 1 ≤ 2*(4*(n:ℝ)+4)*(rankDist (f A) C + rankDist (f T) S) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(4*(n:ℝ)+4))
  nlinarith only [hb',mul_le_mul_of_nonneg_left hx pos.le]
end BSStability
