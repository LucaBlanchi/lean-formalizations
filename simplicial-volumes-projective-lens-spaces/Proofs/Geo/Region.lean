module

public import Proofs.Geo.Outside

/-! Extracting one region and filling constant odd-dimensional chains. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

lemma globe_pair (q : 2*j+1 < N) : globe (A:=A) (antipodal N) (j+1) =
    arc (antipodal N) q (globe (antipodal N) j) +
    negative q (globe (antipodal N) j) := by
  rw [globe_succ _ q,total_range]
  conv_lhs => arg 1; change range 2
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,shift_zero]
  rfl

lemma globe_region (q : 2*j ≤ N) : ∃ a : Sc A (Sphere N) (2*j),
    Cheap a 1 ∧ Inside (First N j) a ∧ Inside (Outside N j) (globe (antipodal N) j - a) ∧
    (j = 0 → globe (antipodal N) j = a) := by
  induction j with
  | zero =>
    exact ⟨_,Cheap.seed _,globe_first (antipodal N) 0,by rw [globe_zero,sub_self];exact inside_zero _,
      fun _ => rfl⟩
  | succ j ih =>
    obtain ⟨a,u,v,w,f⟩ := ih (by omega)
    have l : 2*j+1 < N := by omega
    refine ⟨negative l a,(((u.cone _).push _).cone _).push _,negative_first l v,?_,by simp⟩
    rw [globe_pair l,add_sub_assoc,←map_sub]
    apply (positive_outside l (globe_first _ _)).add
    cases j with
    | zero => rw [f rfl,sub_self,map_zero]; exact inside_zero _
    | succ j => exact negative_outside l ((globe_first _ _).sub v) w

lemma alternating (A : Type) [CommRing A] (k : ℕ) :
    ∑ i : Fin (2*k+2), (-1:A)^i.val = 0 := by
  induction k with
  | zero => simp [Fin.sum_univ_succ]
  | succ k ih =>
    change ∑ i : Fin (2*k+2+2), (-1:A)^i.val = 0
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp [pow_succ,ih]

lemma constant_cycle (y : X) (k : ℕ) :
    bd (cell (A:=A) (ContinuousMap.const (Body (2*k+2)) y)) = 0 := by
  rw [bd_cell]
  have e (i : Fin (2*k+2)) : face i (ContinuousMap.const _ y) =
      ContinuousMap.const (Body (2*k+1)) y := rfl
  simp only [e,←sum_smul,alternating,zero_smul]

def singleton_contract (y : X) : Contraction ({y} : Set X) where
  center := y
  mem := rfl
  f _ := y
  cont := continuousOn_const
  into := by intros; rfl
  start _ h := Eq.symm h
  stop _ _ := rfl

lemma constant_fill {c : Sc A X (2*k+2)} (y : X) (t : Inside ({y} : Set X) (c : Sc A X (2*k+2))) :
    Fills Set.univ c := by
  apply Fills.mono _ (Set.subset_univ {y})
  apply (singleton_contract y).high _ t
  change bd c = 0
  have b : bd c = (0 : Sc A X (2*k+2) →ₗ[A] Sc A X (2*k+1)) c := by
    refine t.ext fun x hx => ?_
    have e : x = ContinuousMap.const _ y := ContinuousMap.ext fun z => hx z
    rw [e,constant_cycle,LinearMap.zero_apply]
  exact b

end CyclicBar.Geo
