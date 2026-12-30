module
public import Proofs.Restrictions

@[expose] public section
noncomputable section
namespace RadicalPC.Size
open MvPolynomial Finset
variable {σ U K : Type} [Field K]
local notation "R" => MvPolynomial σ K
local notation "B" => MvPolynomial U K

/-- Lists are in reverse chronological order. Earlier lines can be reused freely. -/
inductive Step (F : Set R) (r : Bool) (L : List R) : R → Prop where
  | input {P} : P ∈ F → Step F r L P
  | zero : Step F r L 0
  | linear {P} : P ∈ Submodule.span K {Q | Q ∈ L} → Step F r L P
  | var {P} (i : σ) : P ∈ L → Step F r L (P * X i)
  | root {P : R} : r = true → P^2 ∈ L → Step F r L P

theorem Step.combine {F : Set (MvPolynomial σ K)} {r : Bool} {L : List (MvPolynomial σ K)}
    {P Q : MvPolynomial σ K} (a b : K) (hp : P ∈ L) (hq : Q ∈ L) :
    Step F r L (a • P + b • Q) :=
  .linear (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hp))
    (Submodule.smul_mem _ _ (Submodule.subset_span hq)))

inductive Valid (F : Set R) (r : Bool) : List R → Prop where
  | nil : Valid F r []
  | cons {P L} : Step F r L P → Valid F r L → Valid F r (P :: L)

def cost (L : List R) := (L.map fun P => P.support.card).sum

open scoped Classical in
def terms (L : List R) := L.toFinset.biUnion fun P => P.support

theorem terms_card (L : List R) : (terms L).card ≤ cost L := by
  classical
  induction L with
  | nil => simp [terms,cost]
  | cons P L ih =>
    have h : terms (P :: L) = P.support ∪ terms L := by simp [terms]
    rw [h]
    exact (card_union_le ..).trans (by simpa [cost] using Nat.add_le_add_left ih P.support.card)

theorem terms_line {L : List R} {P : R} (h : P ∈ L) : P.support ⊆ terms L := by
  classical
  exact fun _ he => mem_biUnion.mpr ⟨P,List.mem_toFinset.mpr h,he⟩

variable {F : Set (MvPolynomial σ K)} {G : Set (MvPolynomial U K)} {k : ℕ}

theorem restricted_degree [DecidableEq U] (π : σ → U) (x : σ → B)
    (hx : ∀ i, (x i).vars ⊆ {π i}) (P : R) (hk : 0 < k)
    (h : ∀ e ∈ P.support, (e.support.image π).card < k ∨ ∃ i ∈ e.support, x i = 0) :
    (ml (aeval x P)).totalDegree < k := by
  conv_lhs => rw [P.as_sum,map_sum,map_sum]
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hk (by decide : 0 < 1))
  apply totalDegree_finsetSum_le
  intro e he
  rw [aeval_monomial,Finsupp.prod]
  rcases h e he with hs | ⟨i,hi,hx0⟩
  · have hv : (algebraMap K B (P.coeff e) *
        ∏ j ∈ e.support, x j ^ e j).vars ⊆ e.support.image π := by
      apply (vars_mul ..).trans
      rw [algebraMap_eq,vars_C,empty_union]
      apply (vars_prod _).trans
      intro u hu
      obtain ⟨i,hi,hui⟩ := mem_biUnion.mp hu
      have hh := mem_singleton.mp (hx i (vars_pow _ _ hui))
      exact mem_image.mpr ⟨i,hi,hh.symm⟩
    exact (ml_degree_vars _).trans ((card_le_card hv).trans (by omega))
  · have hn := Finsupp.mem_support_iff.mp hi
    rw [prod_eq_zero hi (by rw [hx0,zero_pow hn]),mul_zero,map_zero,totalDegree_zero]
    exact Nat.zero_le _

/-- Only multiplication needs one unit of degree above the restricted lines. -/
theorem simulate_lines (x : σ → MvPolynomial U K) (hf : Boolean G)
    (hx : ∀ i, (x i).totalDegree ≤ 1 ∧ ∀ P : MvPolynomial U K, ml (ml P * x i) = ml (P * x i))
    (hi : ∀ P ∈ F, Derives G false k (aeval x P))
    {L : List (MvPolynomial σ K)} (hL : Valid F false L)
    (hd : ∀ P ∈ L, (ml (aeval x P)).totalDegree < k) :
    ∀ P ∈ L, Derives G false k (ml (aeval x P)) := by
  induction hL with
  | nil => simp
  | @cons Q L step _ ih =>
    have h := ih (fun P hp => hd P (List.mem_cons_of_mem _ hp))
    intro P hp
    rcases List.mem_cons.mp hp with rfl|hp
    · cases step with
      | input hP =>
        have u := hi _ hP
        simpa using u.sub (ml_diff hf _ u.degree)
      | zero => rw [map_zero,map_zero]; exact .zero
      | linear u =>
        clear hd hp
        induction u using Submodule.span_induction with
        | mem P hP => exact h P hP
        | zero => rw [map_zero,map_zero]; exact .zero
        | add _ _ _ _ u v => rw [map_add,map_add]; exact u.add v
        | smul a _ _ u => rw [map_smul,map_smul]; exact u.scale a
      | @var A i ha =>
        have d := hd A (List.mem_cons_of_mem _ ha)
        have u := (h A ha).times (x i) ((Nat.add_le_add_left (hx i).1 _).trans d)
        rw [map_mul,aeval_X,← (hx i).2]
        simpa using u.sub (ml_diff hf _ u.degree)
      | root hr => contradiction
    · exact h P hp

end RadicalPC.Size
