module
public import Proofs.Local
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]

variable {V : Type} [Fintype V] {N : ℕ}

def lin (a : V → ℤ) (x : V → ZMod N) := ∑ j, (a j : ZMod N) * x j
theorem lin_add (a : V → ℤ) (x y : V → ZMod N) : lin a (x+y) = lin a x + lin a y := by
  simp [lin,mul_add,sum_add_distrib]

theorem lin_single [DecidableEq V] (a : V → ℤ) (j : V) (x : ZMod N) :
    lin a (Pi.single j x) = a j * x := by simp [lin,Pi.single_apply,mul_ite]

def FreeRows (a : T → V → ℤ) (N W : ℕ) :=
  (∀ i, ∃ v, IsUnit ((W : ZMod N) * a i v)) ∧
  ∀ i j, i ≠ j → ∃ v, IsUnit ((W : ZMod N) * a i v) ∧ a j v = 0

def coef (a : V → ℤ) (W : ℕ) (x : V → ZMod N) := (W : ZMod N) * lin a x

omit [Fintype T] in
theorem solve (a : T → V → ℤ) (i : T) (v) (h : IsUnit ((W : ZMod N) * a i v)) (r : ZMod N) :
    ∃ x, coef (a i) W x = r ∧ ∀ j, a j v = 0 → coef (a j) W x = 0 := by
  classical
  obtain ⟨u,hu⟩ := h
  refine ⟨Pi.single v (↑(u⁻¹) * r),?_,?_⟩
  · rw [coef,lin_single,← mul_assoc,← hu,Units.mul_inv_cancel_left]
  intro j hj
  simp [coef,lin_single,hj]

theorem coeff_add (a : V → ℤ) (W : ℕ) (x y : V → ZMod N) :
    coef a W (x+y) = coef a W x + coef a W y := by rw [coef,lin_add,mul_add]; rfl

theorem affine_mean {Y Z : Type} [Fintype Y] [AddCommGroup Y] [Fintype Z] [AddCommGroup Z]
    (g : Y → Z) (u : ∀ x y, g (x+y) = g x + g y) (s : Surjective g) (c : Z) (f : Z → ℝ) :
    𝔼 x, f (g x + c) = 𝔼 y, f y := by
  rw [AP.uniform g u s (fun z => f (z+c))]
  exact Fintype.expect_equiv (Equiv.addRight c) _ _ fun _ => rfl

variable {a : T → V → ℤ} [DecidableEq V]
omit [Fintype T] in
theorem single_mean [NeZero N] (i : T) (u : ∃ v, IsUnit ((W:ZMod N)*a i v))
    (c : ZMod N) (f : ZMod N → ℝ) :
    𝔼 x, f (coef (a i) W x + c) = 𝔼 y, f y := by
  apply affine_mean _ (coeff_add _ _)
  obtain ⟨v,hv⟩ := u
  intro r
  obtain ⟨x,e,_⟩ := solve a i v hv r
  exact ⟨x,e⟩

omit [Fintype T] in
theorem double_mean [NeZero N] (u : FreeRows a N W) (i j : T) (ne : i ≠ j)
    (c : T → ZMod N) (f : ZMod N × ZMod N → ℝ) :
    𝔼 x, f (coef (a i) W x + c i,coef (a j) W x + c j) = 𝔼 y, f y := by
  let g (x : V → ZMod N) := (coef (a i) W x,coef (a j) W x)
  have he (x y) : g (x+y) = g x + g y := by simp [g,coeff_add,Prod.mk_add_mk]
  refine affine_mean g he ?_ (c i,c j) f
  rintro ⟨r,s⟩
  obtain ⟨v,hv,b⟩ := u.2 i j ne
  obtain ⟨w,hw,d⟩ := u.2 j i ne.symm
  obtain ⟨x,e,jx⟩ := solve a i v hv r
  obtain ⟨y,k,iy⟩ := solve a j w hw s
  exact ⟨x+y,by simp [g,coeff_add,e,jx j b,k,iy i d]⟩

def kernel (a : T → V → ℤ) (W : ℕ) (b : T → ℕ) (p : ℕ) (z : T → Two) :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    localAvg (fun i x => coef (a i) W x + (b i : ZMod p)) z
  else 0

theorem kernel_error (hp : p.Prime) (u : FreeRows a p W) (b : T → ℕ) (z : T → Two) :
    |kernel a W b p z - base p z| ≤ loss p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [kernel,dite_eq_left hp]
  exact local_error _ (fun i => single_mean i (u.1 i) _) (fun i j ne => double_mean u i j ne _) z
end SimplexRemoval.Sieve
