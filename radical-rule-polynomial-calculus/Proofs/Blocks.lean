module
public import Proofs.SquareZero

@[expose] public section
noncomputable section
namespace RadicalPC
open Finset
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J

def row (T : Type) [Fintype T] (j : J) : Finset (J × T) := {j} ×ˢ univ

def full (I : Finset (J × T)) : Finset J := univ.filter fun j => row T j ⊆ I

def partials (I : Finset (J × T)) := I.filter fun z => z.1 ∉ full I

def joinRows (P : Finset (J × T)) (S : Finset J) := P ∪ (S ×ˢ (univ : Finset T))

def freeRows (P : Finset (J × T)) := univ \ P.image Prod.fst

omit [DecidableEq J] [DecidableEq T] [Fintype J] in
@[simp] theorem mem_row {j i : J} {x : T} : (i,x) ∈ row T j ↔ i = j := by simp [row,eq_comm]

omit [DecidableEq J] [DecidableEq T] [Fintype J] in
@[simp] theorem row_card (j : J) : (row T j).card = t := by simp [row]

@[simp] theorem mem_full (I : Finset (J × T)) (j : J) :
    j ∈ full I ↔ ∀ x : T, (j,x) ∈ I := by
  simp only [full,mem_filter,mem_univ,true_and]
  constructor
  · intro h x; exact h (by simp)
  · rintro h ⟨i,x⟩ hx; rw [mem_row] at hx; subst i; exact h x

theorem decompose (I : Finset (J × T)) : joinRows (partials I) (full I) = I := by
  ext ⟨j,x⟩
  simp only [joinRows,partials,mem_union,mem_filter,mem_product,mem_univ,and_true]
  by_cases h : j ∈ full I
  · simp [h,(mem_full I j).mp h x]
  · simp [h]

theorem inside (I : Finset (J × T)) : full I ⊆ freeRows (partials I) := by
  intro j hj
  apply mem_sdiff.mpr
  refine ⟨mem_univ _,?_⟩
  rintro h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hx).2 hj

theorem join_card (P : Finset (J × T)) (S : Finset J) (hs : S ⊆ freeRows P) :
    (joinRows P S).card = P.card + S.card * t := by
  have hd : Disjoint P (S ×ˢ (univ : Finset T)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (hs (mem_product.mp hy).1)).2 (mem_image_of_mem _ hx)
  rw [joinRows,card_union_of_disjoint hd,card_product,card_univ]

theorem full_join (I : Finset (J × T)) (S : Finset J) (ht : 0 < t) :
    full (joinRows (partials I) S) = S := by
  ext j
  rw [mem_full]
  by_cases h : j ∈ S
  · simp [joinRows,h]
  · simp only [joinRows,partials,mem_union,mem_filter,mem_product,h,false_and,or_false]
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp ht
    exact iff_of_false (fun he => (he x).2 ((mem_full I j).mpr fun y => (he y).1)) id

theorem erase_join (P : Finset (J × T)) {S : Finset J} (hs : S ⊆ freeRows P)
    {j : J} (hj : j ∈ S) :
    joinRows P S \ row T j = joinRows P (S.erase j) := by
  ext ⟨i,x⟩
  by_cases h : i = j
  · subst i
    have e : (j,x) ∉ P := fun m => (mem_sdiff.mp (hs hj)).2 (mem_image_of_mem _ m)
    simp [joinRows,e]
  · simp [joinRows,h]

def Long (D width num : ℕ) := (if width = 1 then 2*(D-width)+1 else D-width+1) ≤ num

theorem slots (I : Finset (J × T)) {D : ℕ} (ht : 0 < t) (hd : I.card + t ≤ D)
    (len : Long D t L) :
    2*(full I).card+1 ≤ (freeRows (partials I)).card ∧ (full I).card + 1 ≤ D/t := by
  have e := join_card (partials I) (full I) (inside I)
  rw [decompose] at e
  constructor
  · rw [freeRows,card_sdiff_of_subset (subset_univ _),card_univ]
    have hi := card_image_le (s := partials I) (f := Prod.fst)
    unfold Long at len
    split at len
    · rename_i h; rw [h,mul_one] at e
      have z : partials I = ∅ := by
        ext ⟨j,x⟩
        have ss := Fintype.card_le_one_iff_subsingleton.mp h.le
        simp [partials,mem_full,show (∀ y, (j,y) ∈ I) ↔ (j,x) ∈ I from
          ⟨fun h => h x,fun m y => by rw [ss.elim y x]; exact m⟩]
      rw [z,card_empty] at e
      simp only [z,image_empty,card_empty]; omega
    · have h := Nat.mul_le_mul_left (full I).card (show 2 ≤ t by omega)
      omega
  · rw [Nat.le_div_iff_mul_le ht,Nat.succ_mul]; omega

theorem row_injective (c : Vec (J × T) K) {D k : ℕ}
    (ht : 0 < t) (hd : k+t ≤ D) (len : Long D t L) (safe : Safe K (D/t))
    (h : ∀ B : Finset (J × T), B.card = k+t → (∑ j ∈ full B, c (B \ row T j)) = 0)
    (I : Finset (J × T)) (hi : I.card = k) : c I = 0 := by
  obtain ⟨size,good⟩ := slots I ht (hi ▸ hd) len
  have inj := incidence (full I).card (freeRows (partials I)) (fun S => c (joinRows (partials I) S))
    (safe.mono good) size
  suffices hh : ∀ S : Finset J, S ⊆ freeRows (partials I) → S.card = (full I).card + 1 →
      (∑ j ∈ S, c (joinRows (partials I) (S.erase j))) = 0 by
    simpa only [decompose] using inj hh (full I) (inside I) rfl
  intro S hs he
  have eq := join_card (partials I) (full I) (inside I)
  rw [decompose,hi] at eq
  have hh := h (joinRows (partials I) S) (by rw [join_card _ _ hs,he,Nat.succ_mul,eq,add_assoc])
  rw [full_join _ _ ht] at hh
  exact (sum_congr rfl fun j hj => congrArg c (erase_join _ hs hj).symm).trans hh

end RadicalPC
