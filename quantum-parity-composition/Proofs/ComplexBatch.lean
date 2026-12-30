module
public import Proofs.Numerals

public import Proofs.ComplexModels
public import Proofs.Parallel

/-! A one-batch algorithm with complex amplitudes and explicit lists
of exactly q addresses, with repetitions and idle calls permitted. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical symmDiff
variable {A W : Type} [Fintype W] {q : ℕ}

def scheduled (s : W → List (Option A)) (x : Cube A) (v : W → ℂ) (i : W) :=
  (word (s i) x:ℂ)*v i

attribute [local instance] ParityComposition.twoAtLeastTwo in
def cparallel (f : Cube A → Bool) (ε : ℝ) (q : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (s : W → List (Option A)) (a : W → ℂ) (M : UnitaryGate W),
    (∀ i,(s i).length = q) ∧ realPart a a = 1 ∧ (∀ u,M.act (M.act u) = u) ∧
    ∀ x,1-2*ε ≤ sign (f x)*realPart (scheduled s x a) (M.act (scheduled s x a))

namespace Schedule

theorem length (s : List (Option A)) : #(supportWord s) ≤ s.length := by
  induction s with
  | nil => simp [supportWord]
  | cons i l ih =>
    cases i with
    | none => simp [supportWord];omega
    | some i =>
      have e : {i} ∆ supportWord l ⊆ Insert.insert i (supportWord l) := by
        intro j; simp [mem_symmDiff];tauto
      rw [supportWord,List.length_cons]
      exact (card_le_card e).trans ((card_insert_le _ _).trans (by omega))

theorem addresses (s : Finset A) (h : #s ≤ q) :
    ∃ l : List (Option A),l.length = q ∧ ∀ x,word l x = Code.mask s x := by
  induction q generalizing s with
  | zero =>
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
    exact ⟨[],rfl,by simp [word,Code.mask]⟩
  | succ q ih =>
    rcases s.eq_empty_or_nonempty with e|⟨j,hj⟩
    · obtain ⟨l,hl,e⟩ := ih ∅ (by simp)
      exact ⟨none::l,by simp [hl],fun x => by
        change letter x none * word l x = _
        rw [e,letter,one_mul];simp_all⟩
    obtain ⟨l,hl,e⟩ := ih (s.erase j) (by rw [card_erase_of_mem hj];omega)
    refine ⟨some j::l,by simp [hl],fun x => ?_⟩
    change sign (x j)*word l x = _
    rw [e]
    exact mul_prod_erase _ (fun i => sign (x i)) hj

theorem equivalence [Fintype A] (f : Cube A → Bool) (ε : ℝ) (q : ℕ) :
    cparallel f ε q ↔ parallel f ε q := by
  constructor
  · rintro ⟨W,_,s,a,M,hs,ha,hm,e⟩
    let T (i : Bool × W) := supportWord (s i.2)
    refine ⟨_,inferInstance,T,splitState a,M.realify,fun i => (length _).trans_eq (hs i.2),
      (splitState_inner _ _).trans ha,fun u => ?_,fun x => ?_⟩
    · change splitState (M.act (M.act (joinState u))) = u
      rw [hm,split_join]
    have eq : batch T x (splitState a) = splitState (scheduled s x a) := by
      unfold scheduled
      rw [split_mul]
      simp only [Probe.word_mask];rfl
    rw [eq]
    exact (e x).trans_eq (congrArg (sign (f x)*·) (splitState_inner _ _).symm)
  rintro ⟨W,_,s,a,M,hs,ha,hm,e⟩
  choose T hT h using fun i => addresses (s i) (hs i)
  refine ⟨_,inferInstance,T,extendState a,M.complexify,hT,(extend_realPart _ _).trans ha,
    Gate.involutive_complex hm,fun x => ?_⟩
  have eq : scheduled T x (extendState a) = extendState (batch s x a) := by
    funext i;simp [scheduled,batch,h,extendState]
  rw [eq,Gate.complex_act,extend_realPart]
  exact e x

end Schedule
end ParityComposition
