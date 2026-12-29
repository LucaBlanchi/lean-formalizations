module

public import Proofs.WordCompare

@[expose] public section

namespace ZeroSeminorm.Words

open Digits

def bundle {α : Type} (l : List α) (f : α → Expr) : Expr :=
  (l.flatMap (fun x => (f x).1), l.flatMap (fun x => (f x).2))

def dropVertex (n : ℕ) (a : Atom) (i : ℕ) : Atom :=
  (List.range (n+1)).map fun j => a.getD (if j < i then j else j+1) 0

def face (n : ℕ) (a : Atom) (i : ℕ) : Expr :=
  if i%2 = 0 then ([dropVertex n a i],[]) else ([],[dropVertex n a i])

def faces (n : ℕ) (a : Atom) := bundle (List.range (n+2)) (face n a)

def border (n : ℕ) (x : Expr) := plus (bundle x.1 (faces n)) (opp (bundle x.2 (faces n)))

variable {G : Type} [Group G] (A : Names G) (n : ℕ)

theorem bundle_value {α : Type} (l : List α) (f : α → Expr) :
    value A n (bundle l f) = (l.map (fun x => value A n (f x))).sum := by
  induction l with
  | nil => exact value_empty _ _
  | cons a l ih =>
    rw [show bundle (a::l) f = plus (f a) (bundle l f) by simp [bundle,plus],
      value_plus,ih,List.map_cons,List.sum_cons]

theorem tuple_drop (a : Atom) (i : Fin (n+2)) :
    tuple A n (dropVertex n a i.val) = tuple A (n+1) a ∘ i.succAbove := by
  funext j
  rw [tuple,dropVertex,List.getD,List.getElem?_eq_getElem (by
    simp only [List.length_map,List.length_range]; exact j.isLt),
    List.getElem_map,List.getElem_range]
  by_cases h : j.val < i.val
  · rw [ite_eq_left h,Function.comp_apply,Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [ite_eq_right h,Function.comp_apply,Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    rfl

theorem face_value (a : Atom) (i : Fin (n+2)) :
    value A n (face n a i) =
      (-1:ℤ)^i.val • simplex ℤ (tuple A (n+1) a ∘ i.succAbove) := by
  simp only [← tuple_drop,neg_one_pow_eq_ite,Nat.even_iff]
  unfold face
  split <;> simp [value,expand_cons]

theorem faces_value (a : Atom) : value A n (faces n a) =
    lower G ℤ n (simplex ℤ (tuple A (n+1) a)) := by
  have H (k : ℕ) :
      value A n (bundle (List.range k) (face n a)) =
        ∑ i ∈ Finset.range k, value A n (face n a i) := by
    rw [bundle_value]
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [faces,H,Finset.sum_range,lower_simplex]
  exact Finset.sum_congr rfl fun i _ => face_value A n a i

theorem border_value (x : Expr) :
    value A n (border n x) = lower G ℤ n (value A (n+1) x) := by
  have E (l : List Atom) : value A n (bundle l (faces n)) =
      lower G ℤ n (expand A (n+1) l) := by
    rw [bundle_value]
    induction l with
    | nil => simp
    | cons a l ih => rw [List.map_cons,List.sum_cons,ih,faces_value,expand_cons,map_add]
  rw [border,value_plus,value_opp,E,E,← sub_eq_add_neg,← map_sub]
  rfl

end ZeroSeminorm.Words
