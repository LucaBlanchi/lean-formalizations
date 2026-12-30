module

public import Proofs.Cross.Degree

/-! Front and rear faces of a simplex on the product. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

def initialD (m n : ℕ) (i : Fin (m+1)) : Fin (m+n+1) := ⟨i.val,by omega⟩
def finalD (m n : ℕ) (i : Fin (n+1)) : Fin (m+n+1) := ⟨m+i.val,by omega⟩

def takeFace (m n : ℕ) (x : Sing (X × Y) (m+n+1)) : Sing X (m+1) :=
  (footX X Y).comp (x.comp (reindex (initialD m n)))

def dropFace (m n : ℕ) (x : Sing (X × Y) (m+n+1)) : Sing Y (n+1) :=
  (⟨Prod.snd,continuous_snd⟩ : C(X × Y,Y)).comp (x.comp (reindex (finalD m n)))

def leftD (m n : ℕ) (i : Fin (m+1)) : Fin (m+n+2) := ⟨i.val,by omega⟩
def rightD (m n : ℕ) (j : Fin (n+1)) : Fin (m+n+2) := ⟨m+1+j.val,by omega⟩

def splitD (m n : ℕ) : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (m+n+2) where
  toFun := Sum.elim (leftD m n) (rightD m n)
  invFun i := if h : i.val < m+1 then .inl ⟨i.val,h⟩ else .inr ⟨i.val-(m+1),by omega⟩
  left_inv := by
    rintro (a|b) <;> simp [leftD,rightD] <;> omega
  right_inv := by
    intro i
    dsimp only
    split <;> apply Fin.ext <;> simp only [Sum.elim_inl,Sum.elim_inr,leftD,rightD];omega

lemma sum_splitD {E : Type} [AddCommMonoid E] (f : Fin (m+n+2) → E) :
    ∑ i, f i = ∑ i, f (leftD m n i) + ∑ j, f (rightD m n j) := by
  rw [←Equiv.sum_comp (splitD m n) f,Fintype.sum_sum_type]
  rfl

lemma restrict_eq {d s t : ℕ} (a : Fin s → Fin d) (b : Fin t → Fin s)
    (x : Body t) : reindex a (reindex b x) = reindex (a ∘ b) x :=
  (StdSimplex.map_comp x b a).symm

lemma take_left (x : Sing (X × Y) (m+n+2)) (i : Fin (m+1)) :
    takeFace m n (face (leftD m n i) x) = face i.castSucc
      ((footX X Y).comp (x.comp (reindex (fun j : Fin (m+2) => ⟨j.val,by omega⟩)))) := by
  have e : (leftD m n i).succAbove ∘ initialD m n =
      (fun j : Fin (m+2) => (⟨j.val,by omega⟩ : Fin (m+n+2))) ∘ i.castSucc.succAbove := by
    funext j
    apply Fin.ext
    unfold Fin.succAbove
    simp only [Function.comp_apply,initialD,leftD]
    simp only [apply_ite,Fin.lt_def,Fin.val_castSucc,Fin.val_succ];split_ifs <;> omega
  apply ContinuousMap.ext
  intro t
  simp only [takeFace,face,ContinuousMap.comp_apply,restrict_eq,e]

lemma drop_left (x : Sing (X × Y) (m+n+2)) (i : Fin (m+1)) :
    dropFace m n (face (leftD m n i) x) = face 0 (dropFace m (n+1) x) := by
  have e : (leftD m n i).succAbove ∘ finalD m n =
      finalD m (n+1) ∘ (0:Fin (n+2)).succAbove := by
    funext j
    apply Fin.ext
    unfold Fin.succAbove
    simp only [Function.comp_apply,finalD,leftD]
    simp only [apply_ite,Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Fin.val_zero];split_ifs <;> omega
  apply ContinuousMap.ext
  intro t
  simp only [dropFace,face,ContinuousMap.comp_apply,restrict_eq,e]

lemma take_right (x : Sing (X × Y) (m+n+2)) (j : Fin (n+1)) :
    takeFace m n (face (rightD m n j) x) = takeFace m (n+1) x := by
  have e : (rightD m n j).succAbove ∘ initialD m n = initialD m (n+1) := by
    funext i
    apply Fin.ext
    unfold Fin.succAbove
    simp only [Function.comp_apply,initialD,rightD]
    simp only [apply_ite,Fin.lt_def,Fin.val_castSucc,Fin.val_succ];split_ifs <;> omega
  apply ContinuousMap.ext
  intro t
  simp only [takeFace,face,ContinuousMap.comp_apply,restrict_eq,e]

lemma drop_right (x : Sing (X × Y) (m+n+2)) (j : Fin (n+1)) :
    dropFace m n (face (rightD m n j) x) = face j.succ (dropFace m (n+1) x) := by
  have e : (rightD m n j).succAbove ∘ finalD m n =
      finalD m (n+1) ∘ j.succ.succAbove := by
    funext i
    apply Fin.ext
    unfold Fin.succAbove
    simp only [Function.comp_apply,finalD,rightD]
    simp only [apply_ite,Fin.lt_def,Fin.val_castSucc,Fin.val_succ];split_ifs <;> omega
  apply ContinuousMap.ext
  intro t
  simp only [dropFace,face,ContinuousMap.comp_apply,restrict_eq,e]

end CyclicBar.Geo
