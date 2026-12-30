module

public import Proofs.Gains.Exact

/-! A common cut separating two singleton masks forces a product law
for the four masses. Within a block the extra factor two precludes it. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k l e f : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v t : Coord}
    {z y x w X Y : Mask} {A D E F : Label}

def swap (i : ℕ) (p : Mask × Mask) := (splice i p.1 p.2,splice i p.2 p.1)

lemma twice (i : ℕ) (p : Mask × Mask) : swap i (swap i p) = p := by simp [swap,splice_twice]

lemma exponent_pair (p : Path a z) (q : Path a y) (l : Via a B i z) (m : Via a B i y)
    (n j : ℕ) :
    exponent a n j z + exponent a n j y =
      exponent a n j (splice i z y) + exponent a n j (splice i y z) := by
  have t := p.clock
  have u := q.clock
  have v := (l.swap m).clock
  have w := (m.swap l).clock
  have := splice_dist a i z y
  unfold exponent;omega

def Pass (c : Coding b a j) (i : ℕ) (A : Label) :=
  ∀ z ∈ fiber a c.lab A, Via a B i z

lemma product_fibers (c : Coding b a j) (h : A ∈ b.labels) (k : D ∈ b.labels) :
    ∑ p ∈ fiber a c.lab A ×ˢ fiber a c.lab D, 2^(exponent a b.m j p.1 + exponent a b.m j p.2) =
      2^((b.place A + (B+a.t B)) + (b.place D + (B+a.t B))) := by
  rw [sum_product,pow_add _ (b.place A + _),←c.mass A h,←c.mass D k,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => pow_add _ _ _

lemma to_pairs (p : Exact c A X) (q : Exact c D Y)
    (r : Exact c E (splice i X Y)) (s : Exact c F (splice i Y X))
    (l : Pass c i A) (m : Pass c i D)
    (x : Mask × Mask) (hx : x ∈ fiber a c.lab A ×ˢ fiber a c.lab D) :
    swap i x ∈ fiber a c.lab E ×ˢ fiber a c.lab F := by
  obtain ⟨z,y⟩ := mem_product.mp hx
  obtain ⟨pz,ez⟩ := mem_fiber.mp z
  obtain ⟨py,ey⟩ := mem_fiber.mp y
  have a₀ := l _ z
  have a₁ := m _ y
  have a₂ := (p.2 _ pz).mp ez
  have a₃ := (q.2 _ py).mp ey
  exact mem_product.mpr ⟨mem_fiber.mpr ⟨a₀.swap a₁,(r.2 _ (a₀.swap a₁)).mpr (a₂.join a₃ a₀ a₁)⟩,
    mem_fiber.mpr ⟨a₁.swap a₀,(s.2 _ (a₁.swap a₀)).mpr (a₃.join a₂ a₁ a₀)⟩⟩

lemma product_law (p : Exact c A X) (q : Exact c D Y)
    (r : Exact c E (splice i X Y)) (s : Exact c F (splice i Y X))
    (l : Pass c i A) (m : Pass c i D) (n : Pass c i E) (o : Pass c i F) :
    b.place A + b.place D = b.place E + b.place F := by
  have inv := to_pairs r s (E:=A) (F:=D) (by rwa [splice_twice]) (by rwa [splice_twice]) n o
  have eq : 2^((b.place A + (B+a.t B)) + (b.place D + (B+a.t B))) =
      2^((b.place E + (B+a.t B)) + (b.place F + (B+a.t B))) := by
    rw [←product_fibers c p.1 q.1,←product_fibers c r.1 s.1]
    refine sum_bij' (fun x _ => swap i x) (fun x _ => swap i x)
      (to_pairs p q r s l m) inv (fun x _ => twice i x) (fun x _ => twice i x) ?_
    intro z hz
    obtain ⟨g,h⟩ := mem_product.mp hz
    exact congrArg ((2:ℕ)^·) (exponent_pair (mem_fiber.mp g).1 (mem_fiber.mp h).1 (l _ g) (m _ h) _ _)
  have := Nat.pow_right_injective (by decide : 2 ≤ 2) eq
  omega

lemma bonus_ne (hu : u ∈ b.actors) (hv : v ∈ b.actors)
    (d : u.1 = v.1) (f : u ≠ v) (g : Adj u.2 v.2) :
    b.place {u} + b.place {v} ≠ b.place {u,v} + b.place ∅ := by
  have h := b.fits _ (b.single _ hu)
  have k := b.fits _ (b.single _ hv)
  have l := b.fits _ (b.pair _ hu _ hv (Or.inr g))
  unfold Board.place Board.weight
  simp only [b.base,b.unit _ hu,b.unit _ hv,b.link _ hu _ hv d g,total_empty,total_single,total_pair _ f]
    at h k l ⊢
  omega

end ChainLengths.Gains
