module
public import Proofs.Ordinary.Integrate

@[expose] public noncomputable section
namespace NonNormalTower.Ordinary
open Function Finset Filter
open scoped Classical

open Monoid Mapping
variable {p : ℕ} {R : Type} [CommRing R]

def right (g : GroupAt p) (e : Edges p R) : Edges p R :=
  fun i => (fun z => (e i).1 (z*g),fun z => (e i).2 (z*g))

omit [CommRing R] in
lemma right_mul (g h : GroupAt p) (e : Edges p R) :
    right (g*h) e = right g (right h e) := by
  funext i; apply Prod.ext <;> funext z <;> simp only [right,mul_assoc]

lemma right_sub (g : GroupAt p) (e f : Edges p R) :
    right g (e-f) = right g e - right g f := rfl

lemma right_add (g : GroupAt p) (e f : Edges p R) :
    right g (e+f) = right g e + right g f := rfl

lemma bd_right (g : GroupAt p) (e : Edges p R) (i : Roles p) (z : GroupAt p) :
    bd (right g e) i z = bd e i (z*g) := by
  simp only [formula,right,mul_assoc]

lemma bd_sub (e f : Edges p R) : bd (e-f) = bd e - bd f :=
  funext fun _ => map_sub (coB _ _) _ _

lemma bd_add (e f : Edges p R) : bd (e+f) = bd e + bd f :=
  funext fun _ => map_add (coB _ _) _ _

lemma bd_scale (r : R) (e : Edges p R) : bd (r • e) = r • bd e :=
  funext fun _ => map_smul (coB _ _) _ _

lemma grad_add (u v : GroupAt p → R) : grad (u+v) = grad u + grad v := by
  funext i; apply Prod.ext <;> funext z <;> simp only [grad,Prod.fst_add,Prod.snd_add,Pi.add_apply] <;> ring

lemma grad_sub (u v : GroupAt p → R) : grad (u-v) = grad u - grad v := by
  funext i; apply Prod.ext <;> funext z <;> simp only [grad,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply] <;> ring

lemma grad_scale (r : R) (u : GroupAt p → R) : grad (r • u) = r • grad u := by
  funext i; apply Prod.ext <;> funext z <;>
    simp [grad,mul_sub]

lemma grad_right (g : GroupAt p) (u : GroupAt p → R) :
    grad (fun z => u (z*g)) = right g (grad u) := by
  funext i; apply Prod.ext <;> funext z <;> simp only [grad,right,mul_assoc]

lemma grad_const (r : R) : grad (fun _ : GroupAt p => r) = 0 := by
  funext i; apply Prod.ext <;> funext z <;> simp [grad]

variable {B : Type} [Group B] (K : Subgroup B)

def tail (z : B) : K :=
  ⟨(Quotient.out (QuotientGroup.mk (s:=K) z))⁻¹*z,
   QuotientGroup.eq.mp (Quotient.out_eq _)⟩

lemma tail_mul (z : B) (g : K) : tail K (z*g) = tail K z*g := by
  have he : (↑(z*g) : B ⧸ K) = ↑z := by
    symm
    rw [QuotientGroup.eq, inv_mul_cancel_left]
    exact g.property
  apply Subtype.ext
  simp only [tail,Subgroup.coe_mul,he,mul_assoc]

def front (z : B) : B := (QuotientGroup.mk (s:=K) z).out

lemma front_mul (z : B) (g : K) : front K (z*g) = front K z := by
  have he : (↑(z*g) : B ⧸ K) = ↑z := by
    symm
    rw [QuotientGroup.eq, inv_mul_cancel_left]
    exact g.property
  rw [front,front,he]

lemma decomp (z : B) : front K z * tail K z = z := by
  exact mul_inv_cancel_left _ _

lemma potential (b : K → B → R)
    (h : ∀ (g k : K) z, b k (z*g) - b (g*k) z + b g z = 0) :
    ∃ u : B → R, ∀ g : K, ∀ z, u (z*g) - u z = b g z := by
  refine ⟨fun z => b (tail K z) (front K z),?_⟩
  intro g z
  dsimp only
  rw [front_mul,tail_mul]
  have e := h (tail K z) g (front K z)
  rw [decomp] at e
  linear_combination -e

end NonNormalTower.Ordinary
