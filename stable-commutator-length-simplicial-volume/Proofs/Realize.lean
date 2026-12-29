module
public import Proofs.Transport
public import Proofs.Extension
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Data.Finsupp.Encodable
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Rot
open Function Classical Set

open scoped commutatorElement

theorem norming {V : Type} [AddCommGroup V] [Module ℝ V] (N : Seminorm ℝ V) (x : V) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, ℓ x = N x ∧ ∀ y, |ℓ y| ≤ N y := by
  let A := LinearMap.toSpanSingleton ℝ V x
  let p := LinearMap.toSpanSingleton ℝ ℝ (N x)
  have he (t : ℝ) : |p t| = N (A t) := by
    simp only [p,A,LinearMap.toSpanSingleton_apply,smul_eq_mul,abs_mul,
      abs_of_nonneg (apply_nonneg N x),map_smul_eq_mul,Real.norm_eq_abs]
  obtain ⟨q,hq⟩ := factor A p (fun t e => abs_eq_zero.mp (by rw [he,e,map_zero]))
  have h (y : A.range) : q y ≤ N y := by
    obtain ⟨y,t,rfl⟩ := y
    change q (A t) ≤ N (A t)
    rw [hq,← he];exact le_abs_self _
  obtain ⟨ℓ,hl,hu⟩ := exists_extension_of_le_sublinear ⟨A.range,q.comp A.range.subtype⟩ N
    (fun c hc y => by rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos hc]) (map_add_le_add N) h
  have E : ℓ (A 1) = q (A 1) := hl ⟨A 1,1,rfl⟩
  rw [hq] at E
  refine ⟨ℓ,by simpa [p,A] using E,fun y => abs_le.mpr ⟨?_,hu y⟩⟩
  have hh := hu (-y)
  rw [map_neg,map_neg_eq_map] at hh
  linarith

theorem faithful_zero : ∃ f : U, Injective (fun n : ℤ => f^n) ∧ ∀ n : ℤ, act (f^n) 0=0 := by
  obtain ⟨f,h,e⟩ := bump (by norm_num : (1:ℝ) ≤ 0+1)
    (show (1:ℝ)/3 ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
    (show (2:ℝ)/3 ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
  have hs : StrictMono (fun n : ℤ => act (f^n) (1/3)) := by
    apply strictMono_int_of_lt_succ;intro n
    rw [zpow_add,zpow_one,mul_act,e]
    exact inc _ (by norm_num)
  exact ⟨f,fun _ _ h' => hs.injective (congrArg (fun g => act g (1/3)) h'),
    fixed_pow f (h _ (outside_left (by norm_num)))⟩

abbrev Grid (I J : Type) := Multiplicative (I →₀ J →₀ ℤ)

def scalar {J : Type} : (J →₀ ℤ) →+ (J →₀ ℝ) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ)

variable {I J : Type} [Nonempty I] (N : I → Seminorm ℝ (J →₀ ℝ))

theorem largest (e : Grid I J) :
    ∃ i : I, ∀ j, N j (scalar (e.toAdd j)) ≤ N i (scalar (e.toAdd i)) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (insert (Classical.arbitrary I) e.toAdd.support)
    (fun j => N j (scalar (e.toAdd j))) (by simp)
  refine ⟨i,fun j => ?_⟩
  by_cases hj : j ∈ e.toAdd.support
  · exact hi j (by simp [hj])
  · rw [Finsupp.notMem_support_iff.mp hj,map_zero,map_zero];exact apply_nonneg _ _

def maximum (e : Grid I J) := N (largest N e).choose (scalar (e.toAdd (largest N e).choose))

theorem maximum_single (i : I) (v : J →₀ ℤ) :
    maximum N (Multiplicative.ofAdd (Finsupp.single i v)) = N i (scalar v) := by
  let e : Grid I J := Multiplicative.ofAdd (Finsupp.single i v)
  have h : e.toAdd i = v := Finsupp.single_eq_same
  refine le_antisymm ?_ (by have H := (largest N e).choose_spec i; rw [h] at H; exact H)
  change N (largest N e).choose (scalar (e.toAdd (largest N e).choose)) ≤ _
  by_cases he : (largest N e).choose=i
  · rw [he,h]
  · have hh : e.toAdd (largest N e).choose=0 := Finsupp.single_eq_of_ne he
    rw [hh,map_zero,map_zero];exact apply_nonneg _ _

abbrev Axis (I J : Type) := (I × (J →₀ ℝ)) ⊕ (I × J)

theorem actions :
    ∃ φ : Grid I J →* (Axis I J → U), Injective φ ∧
      (∀ e n x, |act (φ e x ^ (n:ℕ)) 0| ≤ 2*(n*maximum N e)) ∧
      (∀ e, ∃ x, φ e x = tr (2*maximum N e)) := by
  choose L hL hN using fun i x => norming (N i) x
  obtain ⟨f,hf,h0⟩ := faithful_zero
  let F (e : Grid I J) : Axis I J → U
    | .inl (i,x) => tr (2*L i x (scalar (e.toAdd i)))
    | .inr (i,j) => f^(e.toAdd i j)
  have mul (a b : Grid I J) : F (a*b)=F a*F b := by
    funext x
    have e : (a*b).toAdd = a.toAdd+b.toAdd := rfl
    rcases x with ⟨i,v⟩|⟨i,j⟩
    · simp only [F,e,Pi.mul_apply,Finsupp.add_apply,map_add,mul_add,tr_add]
    · simp only [F,e,Pi.mul_apply,Finsupp.add_apply,zpow_add]
  refine ⟨MonoidHom.mk' F mul,?_,?_,?_⟩
  · intro a b hab
    apply Multiplicative.toAdd.injective
    ext i j
    exact hf (congrFun hab (.inr (i,j)))
  · intro e n x
    have h : 0 ≤ maximum N e := apply_nonneg _ _
    change |act ((F e x)^n) 0| ≤ _
    rcases x with ⟨i,v⟩|⟨i,j⟩
    · dsimp [F]
      rw [tr_pow,tr_act,add_zero,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have hh : |L i v (scalar (e.toAdd i))| ≤ maximum N e :=
        (hN i v _).trans ((largest N e).choose_spec i)
      nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) n)]
    · dsimp [F]
      rw [← zpow_natCast,← zpow_mul,h0,abs_zero]
      positivity
  · intro e
    let i := (largest N e).choose
    refine ⟨.inl (i,scalar (e.toAdd i)),?_⟩
    change tr (2 * L i _ _) = _
    rw [hL];rfl

theorem prescribed_scl (I J : Type) [Nonempty I] [Countable I] [Countable J]
    (N : I → Seminorm ℝ (J →₀ ℝ)) :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (ι : Grid I J →* G), Injective ι ∧
      ∀ i v, scl (ι (Multiplicative.ofAdd (Finsupp.single i v))) = N i (scalar v) := by
  obtain ⟨φ,hφ,hu,hl⟩ := actions N
  let : Countable (Grid I J) := Multiplicative.toAdd.injective.countable
  obtain ⟨G,hG,hfg,ι,hi,e⟩ := transport φ (maximum N) hφ hu hl
  exact ⟨G,hG,hfg,ι,hi,fun i v => (e _).trans (maximum_single N i v)⟩

end DiagonalAmalgam.Rot
end
