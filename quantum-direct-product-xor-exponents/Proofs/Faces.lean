module

public import Proofs.LayerSym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Disjoint pair products, with the unused coordinate set carried explicitly. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S T : Finset (Fin n)} {g f : Vec (Label n h)}


def link (i l : Fin n) (v : Vec (Label n h)) := oracle i v-oracle l v

inductive Face : Finset (Fin n) → ℕ → Vec (Label n h) → Prop
  | start : Face univ h 1
  | more {i l S j v} (prior : Face S (j+1) v) (hi : i ∈ S) (hl : l ∈ S) (ne : i ≠ l) :
      Face ((S.erase i).erase l) j (link i l v)

theorem link_at (i l : Fin n) (x : Label n h) :
    link i l g x = target x * (tone i x-tone l x) * g x := by
  simp [link,oracle,op,flip];ring

theorem Face.le (hg : Face S j g) : j ≤ h := by
  induction hg <;> omega

theorem Face.count (hg : Face S j g) (hn : b+2*h=n) : #S=b+2*j := by
  induction hg with
  | start => simp [hn]
  | more _ hi hl ne ih =>
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hl⟩),card_erase_of_mem hi];omega

theorem Face.balanced (hg : Face S j g) (hn : b+2*h=n) : balances b S g := by
  induction hg with
  | start => exact balanced_all hn _
  | more _ hi hl ne ih =>
    simpa only [map_sub,link,oracle,LinearMap.comp_apply] using (ih.erase hi hl ne).negate

theorem Face.parity (hg : Face S j g) (x : Label n h) :
    g (negate x) = (-1:ℝ)^(h-j) * g x := by
  induction hg with
  | start => simp
  | @more i l U j v hv hi hl ne ih =>
    rw [link_at,link_at,ih,negate_target,negate_tone,negate_tone,
      show h-j=h-(j+1)+1 by have := hv.le;omega,pow_succ]
    ring

theorem Face.swap (hg : Face S j g) {a c : Fin n} (ha : a ∈ S) (hc : c ∈ S)
    (x : Label n h) : g (rename (Equiv.swap a c) x) = g x := by
  induction hg with
  | start => rfl
  | @more i l U j v hv hi hl ne ih =>
    simp only [mem_erase] at ha hc
    rw [link_at,link_at,rename_target,rename_tone,rename_tone,
      Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne ha.2.1.symm hc.2.1.symm,
      Equiv.swap_apply_of_ne_of_ne ha.1.symm hc.1.symm,ih ha.2.2 hc.2.2]

theorem Face.missed (hg : Face S j g) (lt : #T+j < h) :
    ∃ a c : Fin n, a ∉ S ∧ c ∉ S ∧ a ∉ T ∧ c ∉ T ∧
      ∀ x, g (rename (Equiv.swap a c) x) = -g x := by
  induction hg generalizing T with
  | start => omega
  | @more i l U j v hv hi hl ne ih =>
    by_cases h : i ∉ T ∧ l ∉ T
    · refine ⟨i,l,by simp,by simp,h.1,h.2,fun x => ?_⟩
      rw [link_at,link_at,hv.swap hi hl]
      simp only [rename_target,rename_tone,Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_right]
      ring
    let D := (T.erase i).erase l
    have hd : #D < #T := by
      by_cases he : i ∈ T
      · exact lt_of_le_of_lt (card_le_card (erase_subset _ _)) (card_erase_lt_of_mem he)
      have hl' : l ∈ T.erase i := mem_erase.mpr ⟨ne.symm,by tauto⟩
      exact lt_of_lt_of_le (card_erase_lt_of_mem hl') (card_le_card (erase_subset _ _))
    obtain ⟨a,c,ha,hc,hat,hct,e⟩ := ih (T:=D) (by omega)
    have hai : i ≠ a := by rintro rfl;contradiction
    have hci : i ≠ c := by rintro rfl;contradiction
    have hal : l ≠ a := by rintro rfl;contradiction
    have hcl : l ≠ c := by rintro rfl;contradiction
    refine ⟨a,c,by simp [ha],by simp [hc],
      fun hm => hat (mem_erase.mpr ⟨hal.symm,mem_erase.mpr ⟨hai.symm,hm⟩⟩),
      fun hm => hct (mem_erase.mpr ⟨hcl.symm,mem_erase.mpr ⟨hci.symm,hm⟩⟩),fun x => ?_⟩
    rw [link_at,link_at,e,rename_target,rename_tone,rename_tone,Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne hai hci,Equiv.swap_apply_of_ne_of_ne hal hcl]
    ring

theorem Face.peel (hg : Face S j g) {a : Fin n} (ha : a ∉ S) :
    ∃ U l v, Face U (j+1) v ∧ a ∈ U ∧ l ∈ U ∧ a ≠ l ∧
      (∀ i ∈ S, i ∈ U ∧ i ≠ a ∧ i ≠ l) ∧ (g = link a l v ∨ g = -link a l v) := by
  induction hg with
  | start => simp at ha
  | @more i l U j v hv hi hl ne ih =>
    by_cases hai : a=i
    · subst a
      exact ⟨U,l,v,hv,hi,hl,ne,fun t h => by simp only [mem_erase] at h;tauto,Or.inl rfl⟩
    by_cases hal : a=l
    · subst a
      exact ⟨U,i,v,hv,hl,hi,ne.symm,fun t h => by simp only [mem_erase] at h;tauto,
        Or.inr (by simp [link])⟩
    obtain ⟨W,c,w,hw,ha',hc,hac,e,hu⟩ := ih (by simpa [hai,hal] using ha)
    have hwi := e i hi
    have hwl := e l hl
    refine ⟨_,c,_,Face.more hw hwi.1 hwl.1 ne,by simp [hai,hal,ha'],
      by simp [hc,hwi.2.2.symm,hwl.2.2.symm],hac,?_,?_⟩
    · intro t ht
      simp only [mem_erase] at ht
      have := e t ht.2.2
      simp only [mem_erase];tauto
    rcases hu with rfl|rfl
    · left;ext;simp only [link_at]; ring
    right;ext;simp only [link_at,Pi.neg_apply];ring

end DirectProduct.Layers
