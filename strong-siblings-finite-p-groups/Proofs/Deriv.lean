module
public import Proofs.Vec
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)

def last : Fin D.B.dim := ⟨D.B.dim - 1,by have := D.dim; omega⟩
def g := D.B.basis.coord D.last
theorem g_ne : D.g ≠ 0 := by
  intro h
  have H := DFunLike.congr_fun h (D.B.basis D.last)
  rw [g,Module.Basis.coord_apply,Module.Basis.repr_self] at H; simp at H

def T (r : K) : K →ₗ[ZMod p] K :=
  D.B.basis.constr (ZMod p) (fun i => (i.val : K) * D.α ^ (i.val - 1) * r)
theorem T_apply (r : K) (i : Fin D.B.dim) :
    D.T r (D.B.basis i) = (i.val : K) * D.α ^ (i.val - 1) * r :=
  D.B.basis.constr_basis (ZMod p) _ _

theorem T_comm (r y : K) (hy : D.g y = 0) :
    D.T r (D.α*y) = D.α * D.T r y + r*y := by
  rw [← D.B.basis.sum_repr y]
  simp only [Finset.mul_sum,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = D.last
  · have hi : D.B.basis.repr y i = 0 := h.symm ▸ hy
    simp [hi]
  rw [mul_smul_comm,map_smul,map_smul,mul_smul_comm,mul_smul_comm,← smul_add]
  congr 1
  let j : Fin D.B.dim := ⟨i.val+1,by
    have := D.dim
    have : i.val ≠ D.B.dim - 1 := fun e => h (Fin.ext e)
    omega⟩
  have hj : D.α * D.B.basis i = D.B.basis j := by
    rw [D.B.basis_eq_pow,D.B.basis_eq_pow]
    exact (pow_succ' _ _).symm
  rw [hj,T_apply,T_apply,D.B.basis_eq_pow]
  change ((i.val+1 : ℕ) : K) * D.α ^ (i.val + 1 - 1) * r =
    D.α * ((i.val : K) * D.α ^ (i.val - 1) * r) + r * D.α ^ i.val
  cases i.val with
  | zero => simp
  | succ k => simp only [Nat.succ_sub_one,Nat.cast_succ,
      pow_succ]; ring



def adj (r : K) : K →ₗ[ZMod p] K :=
  let E := LinearEquiv.ofBijective (pair D.f)
    (duality D.f fun h => D.f_one (DFunLike.congr_fun h 1))
  E.symm.toLinearMap.comp (((D.T r).dualMap).comp (pair D.f))

theorem adj_mul (r x y : K) : D.f (D.adj r x * y) = D.f (x * D.T r y) := by
  let E := LinearEquiv.ofBijective (pair D.f)
    (duality D.f fun h => D.f_one (DFunLike.congr_fun h 1))
  exact DFunLike.congr_fun (E.apply_symm_apply ((pair D.f x).comp (D.T r))) y

def firstOrder (r : K) : (K × K) →ₗ[ZMod p] (K × K) :=
  (-D.adj r).prodMap (D.T r)

def det (x y : K × K) := x.1*y.2 - y.1*x.2

theorem correction (r : K) (x y : K × K) (hx : D.g x.2 = 0) (hy : D.g y.2 = 0) :
    let t := det (D.firstOrder r x) y + det x (D.firstOrder r y)
    D.f t = 0 ∧ D.f (D.α * t + r * det x y) = 0 := by
  dsimp only [det,firstOrder, LinearMap.prodMap_apply,LinearMap.neg_apply]
  constructor
  · simp only [neg_mul,map_add,map_sub,map_neg,D.adj_mul]; abel
  · rw [show D.α * (-D.adj r x.1 * y.2 - y.1 * D.T r x.2 +
          (x.1 * D.T r y.2 - -D.adj r y.1 * x.2)) + r * (x.1 * y.2 - y.1 * x.2) =
        -(D.adj r x.1 * (D.α*y.2)) + D.adj r y.1 * (D.α*x.2) +
         (x.1 * (D.α * D.T r y.2 + r*y.2) - y.1 * (D.α * D.T r x.2 + r*x.2)) by ring]
    rw [← D.T_comm r _ hy, ← D.T_comm r _ hx]
    simp only [map_add,map_sub,map_neg,D.adj_mul]; abel

