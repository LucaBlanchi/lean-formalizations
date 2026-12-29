module

public import Proofs.Projection
public import Proofs.Moment
import Mathlib.Tactic.Positivity

/-! Price optimizations can equivalently be indexed by all inputs or only
by positive-probability inputs. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A : Type} [Fintype X]

def restrict (S : X → Prop) : Vec X →ₗ[ℝ] Vec (Subtype S) where
  toFun v i := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def includeVec (S : X → Prop) : Vec (Subtype S) →ₗ[ℝ] Vec X where
  toFun v x := if h : S x then v ⟨x,h⟩ else 0
  map_add' v w := by ext x;by_cases h : S x <;>simp [h]
  map_smul' c v := by ext x;by_cases h : S x <;>simp [h]

theorem section_min (S : X → Prop) (P : MetricForm X) (hP : positive P) :
    ∃ L : Vec (Subtype S) →ₗ[ℝ] Vec X, (∀ v,restrict S (L v) = v) ∧
      ∀ v w,restrict S w = v → P (ray (L v)) ≤ P (ray w) := by
  obtain ⟨J,hJ,h⟩ := eliminate hP (univ.filter fun i => ¬ S i)
  refine ⟨J.comp (includeVec S),?_,?_⟩
  · intro v;ext i
    change J (includeVec S v) i.val = v i
    rw [hJ _ _ (by simp [i.property])]
    simp [includeVec,i.property]
  rintro _ w rfl
  refine h _ _ ?_
  intro i hi
  simp at hi
  simp [includeVec,hi,restrict]

def offers (enc : X → Cube A) (D : Y → Vec X → ℝ) (z : ℝ) :=
  {b | ∃ P : MetricForm X, ((∀ a v,D a v ≤ P (ray v)) ∧
      ∀ i v,z^2 * P (ray (toggle enc i v)) ≤ P (ray v)) ∧ b = P 1}

theorem restrict_price [Nonempty Y] (enc : X → Cube A) (D : Y → Vec X → ℝ)
    (z : ℝ) (S : X → Prop) (E : Y → Vec (Subtype S) → ℝ)
    (e : ∀ a v,D a v = E a (restrict S v)) (hD : ∀ a v,0 ≤ D a v)
    (h : (offers enc D z).Nonempty) :
    sInf (offers enc D z) = sInf (offers (enc ∘ Subtype.val) E z) := by
  let W := offers (enc ∘ Subtype.val) E z
  have up : W ⊆ offers enc D z := by
    rintro _ ⟨P,⟨ha,hb⟩,rfl⟩
    refine ⟨transport P (restrict S),⟨?_,?_⟩,?_⟩
    · intro a v;rw [e,transport_ray];exact ha _ _
    · intro i v;rw [transport_ray,transport_ray];exact hb i (restrict S v)
    rw [← show ray (1:Vec X) = 1 by ext;simp [ray],transport_ray]
    congr 1;ext;simp [restrict,ray]
  obtain ⟨a⟩ : Nonempty Y := inferInstance
  have hb : BddBelow (offers enc D z) := by
    refine ⟨0,?_⟩
    rintro _ ⟨P,⟨ha,hb⟩,rfl⟩
    simpa only [show ray (1:Vec X) = 1 by ext;simp [ray]] using (hD a 1).trans (ha a 1)
  have he {c} (hc : c ∈ offers enc D z) : ∃ d ∈ W,d ≤ c := by
    obtain ⟨P,⟨ha,hb⟩,rfl⟩ := hc
    obtain ⟨L,hL,hmin⟩ := section_min S P (fun v => (hD a v).trans (ha a v))
    refine ⟨_,⟨transport P L,⟨?_,?_⟩,rfl⟩,?_⟩
    · intro b v
      rw [transport_ray]
      simpa only [e,hL] using ha b (L v)
    · intro i v
      rw [transport_ray,transport_ray]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (hb i (L v))
      apply hmin
      ext j
      exact congrArg (fun w : Vec (Subtype S) => phase (enc j) (some i)*w j) (hL v)
    rw [← show ray (1:Vec (Subtype S)) = 1 by ext;simp [ray],transport_ray]
    have hl := hmin 1 1 rfl
    rwa [show ray (1:Vec X) = 1 by ext;simp [ray]] at hl
  obtain ⟨_,h₁,_⟩ := he h.some_mem
  exact le_antisymm (csInf_le_csInf hb ⟨_,h₁⟩ up)
    (le_csInf h (fun _ hc => by obtain ⟨_,hd,hle⟩ := he hc;exact (csInf_le (hb.mono up) hd).trans hle))

theorem search_support [Nonempty Y] (enc : X → Cube A) (R : X → Y → Prop)
    {p : Vec X} (hp : law p) {z : ℝ} (hz : z^2 ≤ 1) :
    value enc R p z =
      value (fun x : {x // 0 < p x} => enc x) (fun x a => R x a) (fun x => p x) z := by
  apply restrict_price enc (accepted R p) z (fun x => 0 < p x)
    (accepted (fun x a => R x.val a) (fun x => p x.val)) _ (fun a v => accepted_pos a hp v)
    ⟨_,_,diag_valid enc R hp hz,rfl⟩
  intro a v
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro x hx
    have hh : p x = 0 := le_antisymm (le_of_not_gt fun h => hx ⟨⟨x,h⟩,rfl⟩) (hp.1 _)
    simp [hh]
  intro i;rfl

theorem xor_support (enc : X → Cube A) {p : Vec X} (hp : law p) (F : Vec X)
    {z : ℝ} (hz : z^2 ≤ 1) :
    cohValue enc (signed p F) z = cohValue (fun x : {x // 0 < p x} => enc x)
      (fun x => signed p F x) z := by
  let D (_ : Unit) (v : Vec X) := (dot (signed p F) v)^2
  let E (_ : Unit) (v : Vec {x // 0 < p x}) := (dot (fun i => signed p F i.val) v)^2
  have h : (offers enc D z).Nonempty := by
    have hv := coh_diag enc (signed p F) hz
    exact ⟨_,_,⟨fun _ => hv.1,hv.2⟩,rfl⟩
  have he : ∀ a v,D a v = E a (restrict _ v) := by
    intro a v;unfold D E
    congr 1;symm
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro x hx
      have hh : p x = 0 := le_antisymm (le_of_not_gt fun h => hx ⟨⟨x,h⟩,rfl⟩) (hp.1 _)
      simp [signed,hh]
    intro i;rfl
  simpa [offers,D,E,cohValue,cohValid,Function.comp_def] using
    restrict_price enc D z (fun x => 0 < p x) E he (fun _ _ => sq_nonneg _) h

end DirectProduct
