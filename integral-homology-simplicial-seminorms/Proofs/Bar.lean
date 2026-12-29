module

public import Proofs.Faces
public import Proofs.Full

@[expose] public section

namespace ZeroSeminorm
namespace Bar

noncomputable section

open Cardinal

universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H] {n : ℕ}

/-- Homogeneous bar chains modulo left translation, in coordinates with first
vertex the identity. No quotient by degenerate simplices is taken. -/
abbrev C (G : Type*) (n : ℕ) := Chain (Fin n → G)
abbrev Co (G : Type*) (n : ℕ) := C G n →L[ℝ] ℝ

def normTuple (x : Fin (n+1) → G) : Fin n → G := fun i => (x 0)⁻¹ * x i.succ

def unitTuple (x : Fin n → G) : Fin (n+1) → G := Fin.cons 1 x

def gen (x : Fin (n+1) → G) : C G n := Chain.basis (normTuple x)

@[simp] theorem gen_unit (x : Fin n → G) : gen (unitTuple x) = Chain.basis x := by
  have he : normTuple (unitTuple x) = x := by
    funext j
    simp [normTuple,unitTuple]
  rw [gen,he]

@[simp] theorem norm_gen (x : Fin (n+1) → G) : ‖gen x‖ = 1 := Chain.norm_basis _

theorem gen_inv (a : G) (x : Fin (n+1) → G) :
    gen (fun i => a * x i) = gen x := by
  unfold gen
  congr 1
  funext i
  simp [normTuple,mul_assoc]

theorem gen_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : C G n →L[ℝ] E} (h : ∀ x : Fin (n+1) → G, f (gen x) = g (gen x)) :
    f = g := Chain.ext (fun a => by simpa only [gen_unit] using h (unitTuple a))

theorem gen_bound (f : Co G n) (x : Fin (n+1) → G) : ‖f (gen x)‖ ≤ ‖f‖ := by
  simpa only [norm_gen,mul_one] using f.le_opNorm (gen x)

/-- Bounded extension from tuples of vertices. -/
def fromTuple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin (n+1) → G) → E) (M : ℝ) (hf : ∀ x, ‖f x‖ ≤ M) :
    C G n →L[ℝ] E := Chain.extend (fun x => f (unitTuple x)) M (fun _ => hf _)

theorem fromTuple_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin (n+1) → G) → E} {M : ℝ} {hf : ∀ x, ‖f x‖ ≤ M}
    (hi : ∀ a : G, ∀ x : Fin (n+1) → G, f (fun i => a * x i) = f x)
    (x : Fin (n+1) → G) : fromTuple f M hf (gen x) = f x := by
  rw [fromTuple,gen,Chain.extend_basis]
  have he : unitTuple (normTuple x) = fun i => (x 0)⁻¹ * x i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unitTuple]
    · simp [unitTuple,normTuple]
  rw [he,hi]

def faces (x : Fin (n+2) → G) : C G n :=
  ∑ i : Fin (n+2), (-1:ℝ)^i.val • gen (x ∘ i.succAbove)

def bd (G : Type*) [Group G] (n : ℕ) : C G (n+1) →L[ℝ] C G n :=
  fromTuple faces (n+2) (fun x => by
    exact (norm_sum_le _ _).trans (by simp [norm_smul,norm_pow]))

theorem bd_gen (x : Fin (n+2) → G) : bd G n (gen x) =
    ∑ i : Fin (n+2), (-1:ℝ)^i.val • gen (x ∘ i.succAbove) := by
  refine fromTuple_gen (f := faces) ?_ x
  intro a y
  unfold faces
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg ((-1:ℝ)^i.val • ·) (gen_inv a (y ∘ i.succAbove))

theorem bd_bd (x : C G (n+2)) : bd G n (bd G (n+1) x) = 0 := by
  have h : (bd G n).comp (bd G (n+1)) = 0 := by
    apply gen_ext
    intro y
    rw [ContinuousLinearMap.comp_apply,bd_gen,map_sum]
    simp only [map_smul,bd_gen,Finset.smul_sum,zero_apply]
    exact cancel_faces (n := n+1) (fun a => gen (y ∘ a))
  exact DFunLike.congr_fun h x

def Z (G : Type*) [Group G] (n : ℕ) : Submodule ℝ (Co G n) where
  carrier := {u | ∀ w, u (bd G n w) = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro a b ha hb w
    change a (bd G n w) + b (bd G n w) = 0
    rw [ha w,hb w,add_zero]
  smul_mem' := by
    intro r a ha w
    change r • a (bd G n w) = 0
    rw [ha w,smul_zero]

theorem exact_le (G : Type*) [Group G] (n : ℕ) : Exact (bd G n) ≤ Z G (n+1) := by
  rintro u ⟨f,hf⟩ w
  rw [← hf,bd_bd,map_zero]

/-- Unreduced real bounded cohomology in degree n+1. -/
abbrev HBound (G : Type*) [Group G] (n : ℕ) :=
  Full (bd G n) (Z G (n+1)) (exact_le G n)

theorem countable_bound (G : Type*) [Group G] [Countable G] (n : ℕ) :
    Module.rank ℝ (nullSpace (HBound G n)) ≤ 𝔠 := by
  let B := fullB (bd G n) (Z G (n+1)) (exact_le G n)
  obtain ⟨e,he⟩ := exists_surjective_nat (Fin (n+1) → G)
  let f : Z G (n+1) → ℕ → ℝ := fun z i => z.val (Chain.basis (e i))
  have hf : Function.Injective f := by
    intro x y heq
    refine Subtype.ext (Chain.ext (fun a => ?_))
    obtain ⟨i,rfl⟩ := he a
    exact congrFun heq i
  refine (rank_le_card _ _).trans ((mk_le_of_injective Subtype.val_injective).trans
    ((mk_le_of_surjective B.mkQ_surjective).trans ?_))
  have h := Cardinal.lift_mk_le_lift_mk_of_injective hf
  simpa only [mk_arrow,mk_nat,mk_real,lift_continuum,lift_aleph0,
    continuum_power_aleph0,lift_uzero] using h

end
end Bar
end ZeroSeminorm
