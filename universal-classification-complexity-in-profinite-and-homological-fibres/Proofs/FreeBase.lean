module

public import Proofs.Radical
public import Mathlib.GroupTheory.CoprodI

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid CoprodI Classical

abbrev Family (B : Type) := fun _ : Bool => B

variable {B : Type} [Group B]

def joint (B : Type) [Group B] : Double B →* CoprodI (Family B) :=
  Coprod.lift (CoprodI.of (M:=Family B) (i:=false)) (CoprodI.of (M:=Family B) (i:=true))

def singleCopy (i : Bool) : B →* Double B := if i then Coprod.inr else Coprod.inl

lemma joint_copy (i : Bool) (x : B) : joint B (singleCopy i x) = CoprodI.of (i:=i) x := by
  cases i <;> simp [singleCopy,joint]

lemma joint_injective (B : Type) [Group B] : Function.Injective (joint B) := by
  let f : CoprodI (Family B) →* Double B := CoprodI.lift singleCopy
  have he : f.comp (joint B) = MonoidHom.id _ := by
    apply Coprod.hom_ext <;> apply MonoidHom.ext <;> intro t <;>
      simp [f,joint,lift_of,singleCopy]
  exact Function.LeftInverse.injective (show Function.LeftInverse f (joint B) from
    fun t => DFunLike.congr_fun he t)

lemma first_letter {i j k l : Bool} (a : NeWord (Family B) i j) (b : NeWord (Family B) k l)
    (h : a.prod = b.prod) : i = k := by
  have he : a.toWord = b.toWord := Word.equiv.symm.injective h
  have e : a.toList.head? = b.toList.head? :=
    congrArg (fun w : Word (Family B) => w.toList.head?) he
  rw [NeWord.toList_head?,NeWord.toList_head?] at e
  exact congrArg Sigma.fst (Option.some.inj e)

lemma nonempty_word {g : CoprodI (Family B)} (h : g ≠ 1) :
    ∃ (i j : Bool) (w : NeWord (Family B) i j), w.prod = g := by
  let w := Word.equiv g
  have he : w.prod = g := Word.equiv.symm_apply_apply _
  have hn : w ≠ Word.empty := by intro e; rw [e,Word.prod_empty] at he; exact h he.symm
  obtain ⟨i,j,a,ha⟩ := NeWord.of_word w hn
  exact ⟨i,j,a,(congrArg Word.prod ha).trans he⟩

lemma suffix {i j : Bool} (w : NeWord (Family B) i j) (k : Bool) (x : B)
    (hne : x ≠ 1) (hx : x⁻¹ ≠ w.last) :
    ∃ u : NeWord (Family B) i k, u.prod = w.prod * CoprodI.of (i:=k) x := by
  by_cases h : j = k
  · subst k
    have hh : x⁻¹ * w.inv.head ≠ 1 := by rw [NeWord.inv_head]; exact fun e => hx (eq_of_mul_inv_eq_one e)
    refine ⟨(w.inv.mulHead x⁻¹ hh).inv,?_⟩
    rw [NeWord.inv_prod,NeWord.mulHead_prod,NeWord.inv_prod,map_inv,mul_inv_rev,inv_inv,inv_inv]
  · exact ⟨w.append h (.singleton x hne),by rw [NeWord.append_prod,NeWord.prod_singleton]⟩

lemma witness [Infinite B] (K : Subgroup B) [K.FiniteIndex] (y : B) :
    ∃ x ∈ K, x ≠ 1 ∧ x ≠ y ∧ x⁻¹ ≠ y := by
  have hi : Set.Infinite (K : Set B) := by
    intro hf
    have := (K.finite_iff_finite_and_finiteIndex).mpr ⟨hf,inferInstance⟩
    exact not_finite B
  obtain ⟨x,hx,he⟩ := hi.exists_notMem_finite (show ({1,y,y⁻¹} : Set B).Finite by simp)
  simp at he
  exact ⟨x,hx,he.1,he.2.1,fun e => he.2.2 (by rw [← e,inv_inv])⟩

lemma double_radical (B : Type) [Group B] [Infinite B] : TrivialRadical (Double B) := by
  intro K _ g _ hg
  by_contra hn
  have hn' : joint B g ≠ 1 := fun e => hn (joint_injective _ (e.trans (map_one _).symm))
  obtain ⟨i,j,w,hw⟩ := nonempty_word hn'
  let k := !i
  have hk : k ≠ i := by cases i <;> decide
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := witness (K.comap (singleCopy k)) w.last
  obtain ⟨u,hu⟩ := suffix w k x h₁ h₃
  obtain ⟨v,hv⟩ := suffix w k x⁻¹ (by simpa) (by rwa [inv_inv])
  have e := congrArg (joint B) (hg (singleCopy k x) hx)
  simp only [map_mul,map_inv,joint_copy,← hw,mul_assoc] at e
  apply hk.symm
  apply first_letter (u.append hk v)
    ((NeWord.singleton (M:=Family B) (i:=k) x h₁).append hk (v.append hk w))
  simpa only [NeWord.append_prod,NeWord.prod_singleton,hu,hv,map_inv,mul_assoc] using e

end ProfiniteFibres
