module

public import Proofs.Geo.Boundary3

/-! Eliminating a term whenever the augmented boundary matrix has deficient rank. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


open Matrix Module
variable {ι J : Type} [Fintype ι] {r : ℕ} [NeZero r]

variable {p : ℕ} [Fact p.Prime] {v : ι → A} {t : ι → Tet r}

omit [NeZero r] in lemma row_zero {x : ι → ℤ} (e : matrix3 t *ᵥ x = 0)
    (j : Option (Triangles t)) : ∑ i, (x i:A) * matrix3 t j i = 0 := by
  have h := congrArg (Int.cast : ℤ → A) (congrFun e j)
  simpa [mulVec,dotProduct,mul_comm] using h

lemma closed_kernel {x : ι → ℤ} (e : matrix3 t *ᵥ x = 0) (f : Word (ZMod r) → A) :
    dataValue univ (fun i => (x i:A)) (listTet ∘ t) (signed f) = 0 := by
  simp only [dataValue,Function.comp_apply,signed_tet,←matrix3_eval t,mul_sum,←mul_assoc]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => by rw [←sum_mul,row_zero e,zero_mul]

omit [NeZero r] in lemma degree_kernel {x : ι → ℤ} (e : matrix3 t *ᵥ x = 0) :
    dataValue univ (fun i => (x i:A)) (listTet ∘ t) (tests (fun _ : Fin 1 => false)) = 0 := by
  simp only [dataValue,Function.comp_apply,←degree3_eq]
  exact row_zero e none

lemma trim_tet (h : Presented univ v (listTet ∘ t) 1) {x : ι → ℤ} (e : matrix3 t *ᵥ x = 0)
    {i : ι} (u : IsUnit (x i : A)) :
    ∃ b : ι → A, Presented (univ.erase i) b (listTet ∘ t) 1 := by
  obtain ⟨y,g⟩ := u
  let a := v i * ↑(y⁻¹)
  let b := fun j => v j - a * (x j : A)
  have f : b i = 0 := by simp [b,a,←g,mul_assoc]
  have z (w : Word (ZMod r) → A) :
      dataValue (univ.erase i) b (listTet ∘ t) w =
        dataValue univ v (listTet ∘ t) w - a * dataValue univ (fun j => (x j : A)) (listTet ∘ t) w := by
    simp only [dataValue]
    have y₁ := sum_erase_add _ (fun j => b j * w ((listTet ∘ t) j)) (mem_univ i)
    rw [f,zero_mul,add_zero] at y₁
    rw [y₁]
    simp only [b,sub_mul,mul_assoc,mul_sum,sum_sub_distrib]
  refine ⟨b,fun j _ => h.degree j (mem_univ _),fun f => ?_,?_⟩
  · rw [z,h.closed,closed_kernel e,mul_zero,sub_zero]
  rw [z,degree_kernel e,mul_zero,sub_zero]
  exact h.detects

def Minimal3 (A : Type) [CommRing A] (r : ℕ) [NeZero r] (N : ℕ) :=
  ∀ c : Sc A (Odd r 1) 4, Basis Set.univ c → N ≤ c.support.card

lemma full_rank (h : Presented univ v (listTet ∘ t) 1) (l : Local A p) (d : p ∣ r)
    (q : Minimal3 A r (Fintype.card ι)) : (rational (matrix3 t)).rank = Fintype.card ι := by
  apply rank_primitive _ (Fact.out : p.Prime)
  intro x e i
  by_contra v
  have u : IsUnit (x i : A) := by
    apply l.detects
    rw [map_intCast]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp v
  obtain ⟨b,w⟩ := trim_tet h e u
  have f := (q _ (w.basis l d)).trans (render_card _ _ _ _)
  exact (card_erase_lt_of_mem (mem_univ i)).not_ge (by simpa using f)

lemma sides_rank (h : Presented univ v (listTet ∘ t) 1) (l : Local A p) (d : p ∣ r)
    (q : Minimal3 A r (Fintype.card ι)) (u : ∀ i, v i ≠ 0) :
    (rational (matrix2 t)).rank ≤ Fintype.card ι + 1 := by
  have f : (rational (matrix3 t))ᵀ * rational (matrix2 t) = 0 := by
    ext i j
    have e := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun (matrix_product t) i) j)
    simpa [rational,mul_apply] using e
  have b := rank_add_rank_le_card_of_mul_eq_zero f
  rw [rank_transpose,full_rank h l d q,Fintype.card_option] at b
  have w := triangles_card t u h
  omega

end CyclicBar.Geo
