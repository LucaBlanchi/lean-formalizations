module
public import Proofs.Bands.Inventory

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}
variable {q : ∀ i, Dual (A i)} {w t : List (PushoutI φ)} {m k : ℕ} {a b : ℝ}

lemma Charges.nil : Charges φ q [] 0 0 := by
  intro n
  exact ⟨[],fun _ => [],fun _ => [],rfl,⟨by intros;exact Perm.refl _,by simp,by simp,
    by simp [tags,Fresh],rfl⟩,by simp [sales,sumOn]⟩

lemma Charges.pair (z : PushoutI φ) : Charges φ q [z,z⁻¹] 1 0 := by
  intro n
  obtain ⟨S,T,U,V,u,v,eq,h,t,c⟩ := wire (phrase φ false false z) 0 0 n
  refine ⟨[⟨_,_,_,u⟩,⟨_,_,_,v⟩],fun _ => [],S,rfl,⟨?_,h,by simp,?_,?_⟩,by simp [sales,sumOn]⟩
  · intro j
    simp only [cargo,flatMap_cons,flatMap_nil,append_nil]
    exact ((eq j).append_left _).trans (twice_perm _)
  · intro j; simpa [tags] using t j
  simp [tags,c,add_comm]

lemma Charges.endTerm (z : PushoutI φ) (i : Bool) (x : A i) :
    Charges φ q [z * PushoutI.of i x * z⁻¹] 1 (q i (atom x)) := by
  intro n
  obtain ⟨S,T,U,V,u,v,eq,h,t,c⟩ := wire (phrase φ false i z) 0 n (n+1)
  let a : Arrow ℕ (A i) := ⟨n,n,x,false⟩
  have a1 : wt [a] = x := by simp [a]
  have s := connect u v [a] ⟨rfl,rfl⟩
  rw [a1] at s
  refine ⟨[⟨_,_,_,s⟩],sideWord i [a],S,rfl,⟨?_,h,?_,?_,?_⟩,?_⟩
  · intro j
    simp only [cargo,flatMap_cons,flatMap_nil,append_nil,append_assoc]
    refine (perm_append_comm.append_left _).trans ?_
    rw [← append_assoc]
    exact ((eq j).append_left _ |>.trans (twice_perm _)).append_right _
  · intro k
    by_cases e : i = k
    · subst k;simp [sideWord,a]
    simp [sideWord,e]
  · intro j
    simp only [tags,flatMap_cons,flatMap_nil,append_nil]
    by_cases e : i=j
    · subst j; simpa [sideWord,a] using (t i).cons
    simp [sideWord,e]
    exact ⟨(t j).1,fun k hk => Nat.le_of_succ_le ((t j).2 _ hk)⟩
  · simp [tags,c,add_comm]
  cases i <;> simp [sideWord,a,sales,sumOn]

lemma Charges.vertex (φ : ∀ i, B →* A i) (i : Bool) (x : A i) :
    Charges φ q [PushoutI.of i x] 1 (q i (atom x)) := by
  simpa using Charges.endTerm (q := q) (1 : PushoutI φ) i x

lemma attach {S S' : ∀ k, Word I (A k)} {T T' : Bool → List I}
    {l r : Bool} {z z' : PushoutI φ}
    (h : Travels φ i j x y l false z S T)
    (a : Travels φ j i y x false r z' S' T') :
    Travels φ i i x x l r (z*z') (fun p => S p ++ S' p) (fun p => T p ++ T' p) := by
  have e := connect h a [] rfl
  have he (k : Bool) : sideWord (A := A) (I := I) j [] k = [] := by
    by_cases h : j=k
    · subst k; simp [sideWord]
    simp [sideWord,h]
  simpa [he] using e

end DiagonalAmalgam.Bands
