module
public import Proofs.Cyclic

@[expose] public noncomputable section
namespace NonNormalTower.Power
open Function Finset Filter
open scoped Classical

variable {G : Type} [Group G] {p i j : ℕ} {a b x y : G}

def delta (x y : G) := (y*x)⁻¹*(x*y)

lemma swap (x y : G) : y*x*delta x y = x*y := mul_inv_cancel_left _ _

lemma invert (x y : G) : (delta x y)⁻¹ = delta y x := by simp [delta]

def gens (p : ℕ) (H : Subgroup G) : Set G := {z | ∃ x ∈ H, z = x^p ∨ ∃ y, z = delta x y}

def D (p : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | n+1 => Subgroup.normalClosure (gens p (D p n))

instance normD (p i : ℕ) : (D p i : Subgroup G).Normal := by
  cases i with
  | zero => rw [D]; infer_instance
  | succ n => rw [D]; infer_instance

abbrev quot (G : Type) [Group G] (p i : ℕ) := G ⧸ (D p i : Subgroup G)
def proj (p i : ℕ) : G →* quot G p i := QuotientGroup.mk' _

lemma ker : proj p i x = 1 ↔ x ∈ D p i := QuotientGroup.eq_one_iff x

lemma down (p : ℕ) : Antitone (D p : ℕ → Subgroup G) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [D]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨x,hx,rfl | ⟨y,rfl⟩⟩
  · exact Subgroup.pow_mem _ hx _
  · change delta x y ∈ D p n
    rw [← ker] at hx ⊢
    simp [delta,hx]

lemma step (hx : x ∈ D p i) : x^p ∈ D p (i+1) := by
  rw [D]
  exact Subgroup.subset_normalClosure ⟨x,hx,Or.inl rfl⟩

lemma shift (hx : x ∈ D p i) (y : G) : delta x y ∈ D p (i+1) := by
  rw [D]
  exact Subgroup.subset_normalClosure ⟨x,hx,Or.inr ⟨y,rfl⟩⟩

lemma central (hx : x ∈ D p i) (y : G) :
    Commute (proj p (i+1) x) (proj p (i+1) y) := by
  have h := ker.mpr (shift hx y)
  rw [delta,map_mul,map_inv,map_mul,map_mul,inv_mul_eq_one] at h
  exact h.symm

lemma high (x : G) (p i : ℕ) : x^(p^i) ∈ D p i := by
  induction i with
  | zero => simp [D]
  | succ n ih => rw [pow_succ,pow_mul]; exact step ih

lemma slide (h : ∀ z, Commute (delta x y) z) (n : ℕ) :
    x^n*y = y*x^n*delta x y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, ← swap x y, ← mul_assoc, ← mul_assoc, ih,
      mul_assoc (y*x^n), (h x).pow_left n |>.eq, ← mul_assoc, mul_assoc y, pow_succ]
    simp only [mul_assoc]

lemma expand (h : ∀ z, Commute (delta x y) z) (n : ℕ) :
    (y*x)^n = y^n*x^n*delta x y^(n.choose 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul_assoc, ((h (y*x)).pow_left _).eq, ← mul_assoc,
      ← mul_assoc, mul_assoc (y^n), slide h n, ← mul_assoc, ← mul_assoc, mul_assoc _ (_^n) x]
    simp only [pow_succ, Nat.choose_succ_succ n 1, Nat.choose_one_right, pow_add, mul_assoc]
    rw [← mul_assoc (_^n) x, ((h x).pow_left n).eq, mul_assoc]

end NonNormalTower.Power
