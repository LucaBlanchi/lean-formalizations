module
public import Proofs.Pencil.Cards
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K : Type} [Field K] {r : ℕ}

abbrev Space (K : Type) (r : ℕ) := (Fin (r+1) → K) × (Fin r → K)

theorem space_dim (K : Type) [Field K] (r : ℕ) :
    finrank K (Space K r) = 2*r+1 := by simp [Space,finrank_prod]; omega

def e (K : Type) [Field K] (i : Fin (r+1)) : Space K r := (Pi.single i 1,0)
def f (K : Type) [Field K] (i : Fin r) : Space K r := (0,Pi.single i 1)

def cross (K : Type) [Field K] (a : Fin r ↪ Fin (r+1)) : Form K (Space K r) :=
  ⟨LinearMap.mk₂ K (fun x y : Space K r =>
     ∑ j : Fin r, (x.1 (a j)*y.2 j - y.1 (a j)*x.2 j))
    (by intros; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intros; ring)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; ring)
    (by intros; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intros; ring)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; ring),fun x => by simp⟩

def A (K : Type) [Field K] (r : ℕ) := cross K (Fin.castSuccEmb (n := r))
def B (K : Type) [Field K] (r : ℕ) := cross K (Fin.succEmb r)

theorem cross_f (a : Fin r ↪ Fin (r+1)) (x : Space K r) (j : Fin r) :
    (cross K a).val x (f K j) = x.1 (a j) := by
  simp [cross,f,Pi.single_apply]

theorem cross_e (a : Fin r ↪ Fin (r+1)) (x : Space K r) (i : Fin r) :
    (cross K a).val (e K (a i)) x = x.2 i := by
  simp [cross,e,Pi.single_apply]

@[simp] theorem A_f (x : Space K r) (j : Fin r) :
    (A K r).val x (f K j) = x.1 j.castSucc := cross_f _ _ _
@[simp] theorem B_f (x : Space K r) (j : Fin r) :
    (B K r).val x (f K j) = x.1 j.succ := cross_f _ _ _
@[simp] theorem A_e (x : Space K r) (j : Fin r) :
    (A K r).val (e K j.castSucc) x = x.2 j := cross_e (Fin.castSuccEmb (n := r)) _ _
@[simp] theorem B_e (x : Space K r) (j : Fin r) :
    (B K r).val (e K j.succ) x = x.2 j := cross_e (Fin.succEmb r) _ _
@[simp] theorem A_last (x : Space K r) : (A K r).val (e K (Fin.last r)) x = 0 := by
  simp [A,cross,e,Fin.castSucc_ne_last]
@[simp] theorem B_zero (x : Space K r) : (B K r).val (e K 0) x = 0 := by
  simp [B,cross,e,Fin.succ_ne_zero]

theorem space_ext {T U : Space K r ≃ₗ[K] Space K r}
    (h : ∀ i, T (e K i) = U (e K i)) (g : ∀ j, T (f K j) = U (f K j)) : T = U := by
  apply LinearEquiv.ext
  intro x
  have he : x = (∑ i, x.1 i • e K i) + ∑ j, x.2 j • f K j := by
    ext i <;> simp [e,f,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  rw [he,map_add,map_add,map_sum,map_sum,map_sum,map_sum]
  simp only [map_smul,h,g]

end WordTests.Pencil
