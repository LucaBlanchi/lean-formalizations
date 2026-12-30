module

public import Proofs.Geo.Primitive

/-! Abstract tetrahedra and a count of the triangles of a cycle. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


open Matrix Module
variable {ι J : Type} [Fintype ι] {r : ℕ} [NeZero r]

abbrev Tr (r : ℕ) := ZMod r × ZMod r
abbrev Tet (r : ℕ) := ZMod r × ZMod r × ZMod r

def listTr (u : Tr r) : Word (ZMod r) := [u.1,u.2]
def listTet (u : Tet r) : Word (ZMod r) := [u.1,u.2.1,u.2.2]

def tri (u : Tet r) : Fin 4 → Tr r :=
  ![(u.2.1,u.2.2),(u.1+u.2.1,u.2.2),(u.1,u.2.1+u.2.2),(u.1,u.2.1)]

def signs (u : Tet r) (f : Tr r → A) : A := ∑ i, (-1:A)^i.val * f (tri u i)

omit [NeZero r] in
lemma signs_eq (u : Tet r) (f : Tr r → A) :
    signs u f = f (u.2.1,u.2.2) - f (u.1+u.2.1,u.2.2) + f (u.1,u.2.1+u.2.2) -
      f (u.1,u.2.1) := by
  simp [signs,tri,Fin.sum_univ_succ]
  ring

omit [NeZero r] in
lemma signed_tet (u : Tet r) (f : Word (ZMod r) → A) :
    signed f (listTet u) = signs u (f ∘ listTr) := by
  rw [signs_eq]
  simp [signed,listTet,signedRest,listTr]
  ring

def Triangles (t : ι → Tet r) : Set (Tr r) := Set.range fun z : ι × Fin 4 => tri (t z.1) z.2

def faceIndex (t : ι → Tet r) (z : ι × Fin 4) : Triangles t := ⟨_,Set.mem_range_self z⟩

omit [NeZero r] in
lemma twice (t : ι → Tet r) {v : ι → A} (u : ∀ i, v i ≠ 0)
    (e : Presented univ v (listTet ∘ t) 1) (j : Triangles t) :
    2 ≤ #{z | faceIndex t z = j} := by
  let f (w : Word (ZMod r)) := if w = listTr j.val then (1:A) else 0
  have b : ∑ z : ι × Fin 4, (if faceIndex t z = j then v z.1 * (-1:A)^z.2.val else 0) = 0 := by
    refine Eq.trans ?_ (e.closed f)
    rw [Fintype.sum_prod_type,dataValue]
    apply sum_congr rfl
    intro i _
    rw [Function.comp_apply,signed_tet,signs,mul_sum]
    apply sum_congr rfl
    intro a _
    have q : listTr (tri (t i) a) = listTr j.val ↔ faceIndex t (i,a) = j := by
      simp [listTr,Subtype.ext_iff,faceIndex,Prod.ext_iff]
    simp [f,q,mul_ite]
  rw [←sum_filter] at b
  let S := univ.filter (fun z => faceIndex t z = j)
  obtain ⟨z,hz⟩ := j.property
  have p : z ∈ S := mem_filter.mpr ⟨mem_univ _,Subtype.ext hz⟩
  have h := card_pos.mpr (show S.Nonempty from ⟨_,p⟩)
  change 2 ≤ S.card
  by_contra x
  obtain ⟨w,hw⟩ := card_eq_one.mp (show S.card = 1 by omega)
  change ∑ z ∈ S, _ = 0 at b
  rw [hw,sum_singleton] at b
  exact (IsUnit.mul_left_eq_zero (isUnit_neg_one.pow _)).mp b |> u _

lemma triangles_card (t : ι → Tet r) {v : ι → A} (u : ∀ i, v i ≠ 0)
    (e : Presented univ v (listTet ∘ t) 1) :
    Fintype.card (Triangles t) ≤ 2*Fintype.card ι := by
  have d : 2*Fintype.card (Triangles t) ≤ Fintype.card ι * 4 := calc
    _ = ∑ _j : Triangles t, 2 := by simp [mul_comm]
    _ ≤ ∑ j : Triangles t, #{z | faceIndex t z = j} := sum_le_sum fun j _ => twice t u e j
    _ = _ := by
      have q (j : Triangles t) : #{z | faceIndex t z = j} = ∑ z, if faceIndex t z = j then (1:ℕ) else 0 := by simp
      simp_rw [q]
      rw [sum_comm]
      simp
  omega

end CyclicBar.Geo
