module

public import Proofs.Trim
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Tactic.Group

@[expose] public noncomputable section

namespace TwoProfiles.Tests

def Extension (Q : Type) [Group Q] (m : ℕ) (G : Type) [Group G] :=
  ∃ f : G →* Q, Function.Surjective f ∧ IsMulCommutative f.ker ∧ ∀ x : f.ker, x^m = 1

/-- Bounded test order is equivalent to a finite test list by `FG.finite_list`. -/
def Family (Q : Type) [Group Q] (m : ℕ) (h : (G T : Type) → [Group G] → [Group T] → ℕ) :=
  ∃ n : ℕ, ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
    Extension Q m G → Extension Q m H →
    (∀ (T : Type) [Group T] [Finite T], Nat.card T ≤ n → h G T = h H T) →
    Nonempty (G ≃* H)

def Mixed (Q : Type) [Group Q] (m : ℕ) :=
  ∃ n : ℕ, ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
    Extension Q m G → Extension Q m H →
    (∀ (T : Type) [Group T] [Finite T], Nat.card T ≤ n →
      hL G T = hL H T ∧ hR G T = hR H T) → Nonempty (G ≃* H)

variable {Q G : Type} [Group Q] [Group G]

@[instance_reducible] def comm (G : Type) [Group G] [IsMulCommutative G] : CommGroup G :=
  { (inferInstance : Group G) with mul_comm := mul_comm' }

abbrev Act.Split (A : Act Q) := SemidirectProduct A Q A.ρ

scoped instance [Finite G] [Finite Q] (f : Q →* MulAut G) :
    Finite (SemidirectProduct G Q f) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

namespace Ext

variable (f : G →* Q) (s : Q → G) (hs : Function.RightInverse s f)

def conj (x : G) (a : f.ker) : f.ker :=
  ⟨x * a.val * x⁻¹,(inferInstance : f.ker.Normal).conj_mem _ a.2 x⟩

lemma conj_mul (g h : G) (a : f.ker) :
    conj f (g*h) a = conj f g (conj f h a) := by
  apply Subtype.ext
  change (g*h) * a.val * (g*h)⁻¹ = g * (h * a.val * h⁻¹) * g⁻¹
  group

variable [IsMulCommutative f.ker]

lemma conj_eq (x y : G) (e : f x = f y) (a : f.ker) : conj f x a = conj f y a := by
  let z : f.ker := ⟨y⁻¹*x, by rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]⟩
  have hz : conj f z.val a = a := by
    change z * a * z⁻¹ = a
    rw [mul_comm' z a, mul_inv_cancel_right]
  calc
    _ = conj f (y*z.val) a := by rw [show y*z.val = x from mul_inv_cancel_left y x]
    _ = _ := by rw [conj_mul,hz]

variable [Finite G]

def kernel (hs : Function.RightInverse s f) : Act Q :=
  let _ := comm f.ker
  Act.create f.ker (fun q => conj f (s q))
    (fun x => by
      rw [conj_eq f _ 1 ((hs 1).trans (map_one f).symm)]
      exact Subtype.ext (by change 1 * x.val * (1:G)⁻¹ = x.val; simp))
    (fun p q x => by
      rw [← conj_mul]
      exact conj_eq f _ _ (by rw [hs _, map_mul,hs _,hs _]) x)
    (fun p x y => by
      apply Subtype.ext
      change s p * (x.val*y.val) * (s p)⁻¹ =
        (s p * x.val * (s p)⁻¹) * (s p * y.val * (s p)⁻¹)
      group)

def coord (hs : Function.RightInverse s f) (x : G) : kernel f s hs :=
  ⟨x * (s (f x))⁻¹, by rw [MonoidHom.mem_ker,map_mul,map_inv,hs _,mul_inv_cancel]⟩

def cocycle (hs : Function.RightInverse s f) (p q : Q) : kernel f s hs :=
  ⟨s p * s q * (s (p*q))⁻¹, by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,hs _,hs _,hs _,mul_inv_cancel]⟩

lemma coord_mul (hs : Function.RightInverse s f) (x y : G) :
    coord f s hs (x*y) = coord f s hs x * (kernel f s hs).ρ (f x) (coord f s hs y) *
      cocycle f s hs (f x) (f y) := by
  apply Subtype.ext
  change x*y * (s (f (x*y)))⁻¹ = x*(s (f x))⁻¹ *
    (s (f x)*(y*(s (f y))⁻¹)*(s (f x))⁻¹) * (s (f x)*s (f y)*(s (f x*f y))⁻¹)
  rw [map_mul]
  group

lemma coord_ker (hs : Function.RightInverse s f) (x : kernel f s hs) :
    coord f s hs x.val = x * coord f s hs 1 := by
  apply Subtype.ext
  change x.val * (s (f x.val))⁻¹ = x.val * (1 * (s (f 1))⁻¹)
  rw [MonoidHom.mem_ker.mp x.2, map_one,one_mul]

end Ext
end TwoProfiles.Tests
