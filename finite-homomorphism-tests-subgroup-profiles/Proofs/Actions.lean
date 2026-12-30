module

public import Proofs.HomCount
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public noncomputable section

namespace TwoProfiles.Tests

/-- A finite abelian group with operators. -/
structure Act (Q : Type) [Group Q] where
  M : Type
  [group : CommGroup M]
  [fin : Finite M]
  ρ : Q →* MulAut M

attribute [instance] Act.group Act.fin
variable {Q : Type} [Group Q]

instance : CoeSort (Act Q) Type := ⟨Act.M⟩

namespace Act
variable (A B C : Act Q)

def create (M : Type) [CommGroup M] [Finite M] (a : Q → M → M)
    (one : ∀ x, a 1 x = x) (mul : ∀ p q x, a (p*q) x = a p (a q x))
    (hom : ∀ p x y, a p (x*y) = a p x * a p y) : Act Q where
  M := M
  ρ := {
    toFun p := {
      toFun := a p
      invFun := a p⁻¹
      map_mul' := hom p
      left_inv := fun x => by rw [← mul,inv_mul_cancel,one]
      right_inv := fun x => by rw [← mul,mul_inv_cancel,one] }
    map_one' := MulEquiv.ext one
    map_mul' p q := MulEquiv.ext (mul p q) }

@[simp] lemma one_apply (x : A) : A.ρ 1 x = x := by rw [map_one]; rfl

lemma mul_apply (p q : Q) (x : A) : A.ρ (p*q) x = A.ρ p (A.ρ q x) := by
  rw [map_mul]; rfl

@[simp] lemma inv_apply (q : Q) (x : A) : A.ρ q⁻¹ (A.ρ q x) = x := by
  rw [← mul_apply,inv_mul_cancel,one_apply]

@[simp] lemma apply_inv (q : Q) (x : A) : A.ρ q (A.ρ q⁻¹ x) = x := by
  rw [← mul_apply,mul_inv_cancel,one_apply]

def Killed (m : ℕ) := ∀ x : A, x^m = 1

def Respects (f : A → B) := ∀ (q : Q) (x : A), f (A.ρ q x) = B.ρ q (f x)

lemma Respects.comp {A B C : Act Q} {f : A → B} {g : B → C}
    (hg : B.Respects C g) (hf : A.Respects B f) :
    A.Respects C (g ∘ f) := by
  intro q x
  simp only [Function.comp_apply,hf q,hg q]

lemma Respects.symm {A B : Act Q} {f : A ≃* B} (hf : A.Respects B f) :
    B.Respects A f.symm := by
  intro q x
  apply f.injective
  simp only [hf q,MulEquiv.apply_symm_apply]

def Indec :=
  Nontrivial A ∧ ∀ f : A →* A, A.Respects A f → (∀ x, f (f x) = f x) →
    (∀ x, f x = 1) ∨ ∀ x, f x = x

/-- Boundedness formulation, equivalent to finiteness of the list of types. -/
def Bounded (Q : Type) [Group Q] (m : ℕ) :=
  ∃ b : ℕ, ∀ A : Act Q, A.Killed m → A.Indec → Nat.card A ≤ b

def restrict {D : Type} [Group D] (π : D →* Q) : Act D :=
  { M := A.M, ρ := A.ρ.comp π }

def sub (S : Subgroup A) (hs : ∀ q : Q, ∀ x ∈ S, A.ρ q x ∈ S) : Act Q :=
  create S (fun q x => ⟨A.ρ q x.1, hs q _ x.2⟩)
    (fun _x => Subtype.ext (A.one_apply _))
    (fun p q _x => Subtype.ext (A.mul_apply p q _))
    (fun p x y => Subtype.ext (map_mul (A.ρ p) x.val y.val))

def pi {I : Type} [Finite I] (U : I → Act Q) : Act Q :=
  create (∀ i, U i) (fun q x i => (U i).ρ q (x i))
    (fun _x => funext fun _ => one_apply ..)
    (fun _p _q _x => funext fun _ => mul_apply ..)
    (fun p x y => funext fun i => map_mul ((U i).ρ p) (x i) (y i))

def iter (f : A →* A) (n : ℕ) : A →* A where
  toFun := f^[n]
  map_one' := by induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply,map_one,ih]
  map_mul' x y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,map_mul,
        Function.iterate_succ_apply',Function.iterate_succ_apply']

lemma Respects.iter {A : Act Q} {f : A →* A} (hf : A.Respects A f) (n : ℕ) :
    A.Respects A (A.iter f n) := by
  intro q x
  change f^[n] (A.ρ q x) = A.ρ q (f^[n] x)
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',hf q]

lemma stable_iterate {α : Type} [Finite α] (f : α → α) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, f^[n] (f^[n] x) = f^[n] x := by
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => f^[i]
  obtain ⟨i,d,hd,e⟩ : ∃ i d : ℕ, 0 < d ∧ f^[i+d] = f^[i] := by
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨i,j-i,by omega,by rw [show i+(j-i) = j by omega]; exact e.symm⟩
    · exact ⟨j,i-j,by omega,by rw [show j+(i-j) = i by omega]; exact e⟩
  have every (r : ℕ) : f^[i+r*d] = f^[i] := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Function.iterate_add, ih, ← Function.iterate_add, e]
  let n := (i+1)*d
  have hn : i+1 ≤ n := Nat.le_mul_of_pos_right _ hd
  refine ⟨n,by omega,fun x => ?_⟩
  have step : f^[i+n] = f^[i] := every (i+1)
  have he : f^[n+n] = f^[n] := by
    rw [show n+n = (n-i)+(i+n) by omega,Function.iterate_add,step,
      ← Function.iterate_add,show n-i+i = n by omega]
  exact congrFun (by rw [Function.iterate_add] at he; exact he : f^[n] ∘ f^[n] = f^[n]) x

lemma Indec.fitting {A : Act Q} (h : A.Indec) {f : A →* A}
    (hf : A.Respects A f) (hn : ¬ Function.Injective f) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, f^[n] x = 1 := by
  obtain ⟨n,hn',e⟩ := stable_iterate f
  rcases h.2 _ (hf.iter n) e with hz|ho
  · exact ⟨n,hn',hz⟩
  exfalso
  apply hn
  intro x y he
  rw [← ho x,← ho y]
  change f^[n] x = f^[n] y
  cases n with
  | zero => cases hn'
  | succ n => rw [Function.iterate_succ_apply,he,Function.iterate_succ_apply]

end Act
end TwoProfiles.Tests
