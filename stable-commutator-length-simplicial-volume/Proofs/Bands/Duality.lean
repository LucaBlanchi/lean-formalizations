module
public import Proofs.Bands.Bavard

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

open scoped commutatorElement
variable {G : Type} [Group G] {w : List G} {r : ℝ}

variable {f : Dual G}

lemma eval_cost (hf : QM 1 f) {g : G} {k : ℕ} (h : Rot.Cost k g) :
    f (atom g) ≤ 2*k := by
  induction k generalizing g with
  | zero => rw [show g = 1 from h,hf.one];simp
  | succ k ih =>
    obtain ⟨x,y,z,rfl,hz⟩ := h
    have e := (abs_le.mp (hf.defect (x*y*x⁻¹) y⁻¹)).1
    have hi := hf.power y (-1)
    rw [zpow_neg_one] at hi
    rw [hf.conj,← commutatorElement_def] at e
    push_cast at hi ⊢
    linarith [(abs_le.mp (hf.defect ⁅x,y⁆ z)).1,ih hz]

lemma eval_batch (hf : QM 1 f) (n : ℕ) (l : List G) :
    n*sumOn (fun x => f (atom x)) l ≤ f (atom (batch l n)) + l.length := by
  induction l with
  | nil => simp [sumOn,batch,hf.one]
  | cons x l ih =>
    have e := (abs_le.mp (hf.defect (x^n) (batch l n))).2
    have hp := hf.power x n
    rw [zpow_natCast] at hp
    rw [sumOn_cons,show batch (x::l) n = x^n * batch l n from rfl,length_cons]
    push_cast at hp ⊢
    linarith

lemma duality :
    (∀ (n k : ℕ), Rot.Cost k (batch w n) → n*r ≤ 2*k + w.length) ↔
      ∃ f : Dual G, QM 1 f ∧ r ≤ sumOn (fun x => f (atom x)) w := by
  refine ⟨bavard_lower,?_⟩
  rintro ⟨f,hf,hr⟩ n k h
  linarith [eval_batch hf n w,eval_cost hf h,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) n)]

lemma extremal {g : G} : ∃ f : Dual G, QM 1 f ∧ 2 * Rot.scl g ≤ f (atom g) := by
  suffices hh : ∀ (n k : ℕ), Rot.Cost k (batch [g] n) →
      n*(2*Rot.scl g) ≤ 2*k + [g].length by
    simpa [sumOn] using bavard_lower hh
  intro n k h
  by_cases hn : n = 0
  · simp [hn]; positivity
  have lb : BddBelow (Rot.sclSet g) := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,b,_,_,rfl⟩
    positivity
  have hu : Rot.scl g ≤ k/(n:ℝ) :=
    csInf_le lb ⟨n,k,Nat.pos_of_ne_zero hn,by simpa [batch] using h,rfl⟩
  linarith [(le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hu, Nat.cast_nonneg (α:=ℝ) [g].length]

lemma preserved {H : Type} [Group H] (i : G →* H) (hi : Preserves i) (g : G)
    (hg : (Rot.sclSet g).Nonempty) : Rot.scl (i g) = Rot.scl g := by
  have sub : Rot.sclSet g ⊆ Rot.sclSet (i g) := by
    rintro _ ⟨n,k,hn,h,rfl⟩
    exact ⟨n,k,hn,by simpa using h.map i,rfl⟩
  apply le_antisymm
  · refine csInf_le_csInf ?_ hg sub
    refine ⟨0,?_⟩
    rintro _ ⟨a,b,_,_,rfl⟩
    positivity
  obtain ⟨q,hq,h⟩ := extremal (g:=g)
  obtain ⟨p,hp,rfl⟩ := hi 1 zero_le_one q hq
  rw [LinearMap.comp_apply,push_atom] at h
  apply le_csInf (hg.mono sub)
  rintro _ ⟨n,k,hn,hk,rfl⟩
  have ha := hp.power (i g) n
  rw [zpow_natCast] at ha
  push_cast at ha
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hn']
  linarith [mul_le_mul_of_nonneg_left h hn'.le,eval_cost hp hk]

end DiagonalAmalgam.Bands
