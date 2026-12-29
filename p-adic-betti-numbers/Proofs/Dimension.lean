module

public import Proofs.Intertwine
public import Proofs.Weyl
public import Proofs.Limit

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset Filter
open scoped Topology

variable {p M : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]
variable {w u v : ℤ_[p]}

variable (j : ℕ) (c : Bool)

def inputs (K : Type) [Field K] (w u v : ℤ_[p]) (M : ℕ) :=
  system (K := K) (V := Grid p M K) M w u v j c (A p M K) (P p M K)

def passed (w u v : ℤ_[p]) (q n : ℕ) := 4 < n ∧ success w u v j c q (n-2)

variable [NeZero (p : K)] [IsAlgClosed K]

variable (hj : j < p)

include hj in
theorem inputs_iff (q : ℕ) [CharP K q] (hw : residue w 1 = 1)
    (hu : residue u 1 = 1) (hv : residue v 1 = 1) (f : Grid p M K) :
    f ∈ inputs j c K w u v M ↔
      ∀ i : Freq p M K, (∀ j, coeff i f j = coeff i f 0) ∧
        (coeff i f ≠ 0 → passed j c w u v q i.fst.val) := by
  have : NeZero ((p^M : ℕ) : K) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  rw [inputs,grid_system]
  exact forall_congr' fun i => system_on_fibre q j hj c hw hu hv (prim i)
    (Nat.le_of_lt_succ i.fst.isLt) _

def coords (w u v : ℤ_[p]) (q M : ℕ) :
    inputs j c K w u v M →ₗ[K] ({i : Freq p M K // passed j c w u v q i.fst.val} → K) where
  toFun x i := coeff i.val x.val 0
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp

include hj in
theorem coords_bijective (q : ℕ) [CharP K q] (hw : residue w 1 = 1)
    (hu : residue u 1 = 1) (hv : residue v 1 = 1) :
    Function.Bijective (coords j c (K := K) w u v q M) := by
  constructor
  · intro f g h
    apply Subtype.ext
    apply coeff_ext
    intro i
    have hf := (inputs_iff j c hj q hw hu hv _).mp f.property i
    have hg := (inputs_iff j c hj q hw hu hv _).mp g.property i
    by_cases hi : passed j c w u v q i.fst.val
    · funext j
      rw [hf.1,hg.1]
      exact congrFun h ⟨i,hi⟩
    · rw [not_not.mp (mt hf.2 hi),not_not.mp (mt hg.2 hi)]
  · intro y
    obtain ⟨g,hg⟩ := coeff_all (fun (i : Freq p M K) _ =>
      if h : passed j c w u v q i.fst.val then y ⟨i,h⟩ else 0)
    have h : g ∈ inputs j c K w u v M := by
      rw [inputs_iff j c hj q hw hu hv]
      intro i
      rw [hg]
      refine ⟨fun _ => rfl,fun hn => ?_⟩
      by_contra ht
      apply hn
      funext j
      simp [ht]
    refine ⟨⟨g,h⟩,?_⟩
    funext i
    change coeff i.val g 0 = y i
    rw [hg,dite_eq_left i.property]

include hj in
theorem dimension (q : ℕ) [CharP K q] (hw : residue w 1 = 1) (hu : residue u 1 = 1)
    (hv : residue v 1 = 1) :
    Module.finrank K (inputs j c K w u v M) =
      ∑ n ∈ range (M+1), if passed j c w u v q n then (p^n).totient else 0 := by
  let e := LinearEquiv.ofBijective _ (coords_bijective j c hj (M := M) (K := K) q hw hu hv)
  rw [e.finrank_eq,Module.finrank_pi,filtered_card]

theorem contribution (q : ℕ) [CharP K q] (hw : residue w 1 = 1) (hu : residue u 1 = 1)
    (hv : residue v 1 = 1) (n : ℕ) :
    (Module.finrank K (inputs 1 true K w u v (n+1)) : ℤ_[p]) =
      increments 2 1 1 ((p:ℤ)-1) w u v q n := by
  rw [dimension 1 true hp.out.one_lt q hw hu hv,show n+1+1=2+n by omega,sum_range_add]
  have h : (∑ i ∈ range 2, if passed 1 true w u v q i then (p^i).totient else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [ite_eq_right (fun h => by have := h.1; omega)]
  rw [h,zero_add,Nat.cast_sum,increments]
  apply sum_congr rfl
  intro i _
  rw [show 2+i=i+1+1 by omega,Nat.totient_prime_pow_succ hp.out,
    show passed 1 true w u v q (i+1+1) ↔ 2 < i ∧ Accepts w u v q i by
      unfold passed; rw [show i+1+1-2=i by omega]; simp only [success, Accepts, true_implies]; exact and_congr_left' (by omega)]
  split
  · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.out.pos,Nat.cast_one,Int.cast_sub,
      Int.cast_natCast,Int.cast_one,one_mul,add_comm 1 i,mul_comm]
  · simp

omit [NeZero (p : K)] [IsAlgClosed K] in
theorem realize (S : Set ℕ) (z : ℤ) :
    ∃ (w u v B : ℤ_[p]) (y : ℕ → ℤ_[p]), residue w 1=1 ∧ residue u 1=1 ∧ residue v 1=1 ∧
      (∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K q],
        Tendsto (fun n => B + (Module.finrank K (inputs 1 true K w u v (n+1)) : ℤ_[p]))
          atTop (𝓝 (y q))) ∧ Outcome p S z y := by
  obtain ⟨w,u,v,B,y,hw,hu,hv,ht,hO⟩ := characteristic_limit (p := p) S z 2 1 1
    (by decide) ((p:ℤ)-1) (by have := hp.out.two_le; omega)
  refine ⟨w,u,v,B,y,hw,hu,hv,?_,hO⟩
  intro q hq K f a t
  have : NeZero (p : K) := ⟨Weyl.characteristic_ne K hp.out hq⟩
  simp_rw [contribution q hw hu hv]
  exact ht q hq

end PadicBetti.Affine
