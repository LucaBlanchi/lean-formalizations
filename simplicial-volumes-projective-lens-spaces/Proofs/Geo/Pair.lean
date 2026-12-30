module

public import Proofs.Geo.Read
public import Proofs.Padic

/-! Singular evaluation of bar cochains. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {G : Type} [AddCommGroup G]

lemma signed_two (f : Word G → F) : signed f = delta f := by
  have hr (f : Word G → F) (w : Word G) : signedRest f w = rest f w := by
    induction w generalizing f with
    | nil => rfl
    | cons a w ih =>
      cases w with
      | nil => rfl
      | cons b w => rw [signedRest,rest,ih,CharTwo.sub_eq_add]
  funext w
  simp [signed,delta,hr,CharTwo.sub_eq_add]

lemma signed_int (f : Word G → ℤ) (w : Word G) :
    signed (fun v => (f v : A)) w = (integerDelta f w : A) := by
  have hr (f : Word G → ℤ) (w : Word G) :
      signedRest (fun v => (f v : A)) w = (integerRest f w : A) := by
    induction w generalizing f with
    | nil => simp [signedRest,integerRest]
    | cons a w ih =>
      cases w with
      | nil => rfl
      | cons b w =>
        rw [signedRest,integerRest,Int.cast_sub,←ih]
  cases w <;> simp [signed,integerDelta,hr]

def pair (h : Order N r) (n : ℕ) (f : Word (ZMod r) → A) :
    Sc A (Lens h) (n+1) →ₗ[A] A := applyCell fun x => f (read x)

@[simp] lemma pair_cell (f : Word (ZMod r) → A) (x : Sing (Lens h) (n+1)) :
    pair h n f (cell x) = f (read x) := applyCell_cell _ _

lemma pair_bd (f : Word (ZMod r) → A) (z : Sc A (Lens h) (n+2)) :
    pair h n f (bd z) = pair h (n+1) (signed f) z := by
  have e : (pair h n f).comp bd = pair h (n+1) (signed f) := by
    refine cell_ext fun x => ?_
    simp only [LinearMap.comp_apply,bd_cell,map_sum,map_smul,pair_cell,smul_eq_mul,signed_read]
  exact LinearMap.congr_fun e z

lemma pair_sum (f : Word (ZMod r) → A) (z : Sc A (Lens h) (n+1)) :
    pair h n f z = ∑ x ∈ z.support, z x * f (read x) := by
  rw [pair,applyCell,Finsupp.linearCombination_apply]
  rfl

lemma annihilate {f : Word (ZMod r) → F} (hf : Coclosed n f)
    {z : Sc F (Lens h) (n+1)} (hz : Fills Set.univ z) : pair h n f z = 0 := by
  obtain ⟨a,_,rfl⟩ := hz
  rw [pair_bd,signed_two,pair_sum]
  exact sum_eq_zero fun x _ => by rw [hf _ (read_length x),mul_zero]

def words (z : Sc F (Lens h) (n+1)) : Chain (ZMod r) := z.support.toList.map read

lemma words_uniform (z : Sc F (Lens h) (n+1)) : Uniform (words z) n := by
  intro w hw
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
  exact read_length x

lemma words_eval (f : Word (ZMod r) → F) (z : Sc F (Lens h) (n+1)) :
    CyclicBar.eval (words z) f = pair h n f z := by
  rw [CyclicBar.eval,words,List.map_map,Finset.sum_map_toList,pair_sum]
  apply sum_congr rfl
  intro x hx
  have e : z x = 1 := (by decide : ∀ a : F, a ≠ 0 → a = 1) _ (Finsupp.mem_support_iff.mp hx)
  rw [e,one_mul]
  rfl

lemma words_cycle {z : Sc F (Lens h) (n+2)} (hz : bd z = 0) : CyclicBar.Cycle (words z) := by
  intro f
  rw [words_eval,←signed_two,←pair_bd,hz,map_zero]

end CyclicBar.Geo
