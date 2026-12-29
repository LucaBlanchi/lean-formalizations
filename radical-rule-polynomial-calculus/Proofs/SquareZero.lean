module
public import Proofs.Incidence

@[expose] public section
noncomputable section
namespace RadicalPC
open Finset
variable {K A : Type} [Field K] [DecidableEq A] {b : ℕ}

abbrev Vec (A K : Type) := Finset A → K

def up (v : Vec A K) : Vec A K := fun I => ∑ i ∈ I, v (I.erase i)

def shift (i : A) (v : Vec A K) : Vec A K := fun I => if i ∈ I then v (I.erase i) else 0

def base (A K : Type) [DecidableEq A] [Field K] : Vec A K := fun I => if I = ∅ then 1 else 0

def Below (b : ℕ) (v : Vec A K) := ∀ I : Finset A, b ≤ I.card → v I = 0

def Good (b : ℕ) (v : Vec A K) := ∃ q, Below b q ∧ up q - q = v

variable {v w : Vec A K}

@[simp] theorem up_zero : up (0 : Vec A K) = 0 := by ext; simp [up]
@[simp] theorem up_add (v w : Vec A K) : up (v+w) = up v + up w := by
  ext; simp [up,sum_add_distrib]
@[simp] theorem up_smul (c : K) (v : Vec A K) : up (c • v) = c • up v := by
  ext; simp [up,mul_sum]
@[simp] theorem shift_twice (i : A) (v : Vec A K) : shift i (shift i v) = 0 := by
  ext; simp [shift]
theorem shift_sub (i : A) (v w : Vec A K) :
    shift i (v-w) = shift i v - shift i w := by
  ext; simp [shift]; split <;> simp
theorem shift_comm (i : A) (v : Vec A K) :
    shift i (up v) = up (shift i v) := by
  ext I
  by_cases hi : i ∈ I
  · simp only [shift,hi,ite_true,up]
    rw [← add_sum_erase I _ hi]
    simp only [notMem_erase,ite_false,zero_add]
    apply sum_congr rfl
    intro j hj
    rw [ite_eq_left (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩),erase_right_comm]
  · simp [up,shift,hi]

theorem sum_shift [Fintype A] (v : Vec A K) : ∑ i, shift i v = up v := by
  ext I
  simp [sum_apply,shift,up]

theorem good_zero : Good b (0 : Vec A K) := ⟨0,fun _ _ => rfl,by simp⟩

theorem Good.add (hv : Good b v) (hw : Good b w) : Good b (v+w) := by
  obtain ⟨q,hq,rfl⟩ := hv
  obtain ⟨p,hp,rfl⟩ := hw
  refine ⟨q+p,fun I hi => by simp [hq I hi,hp I hi],?_⟩
  rw [up_add,add_sub_add_comm]

theorem Good.smul (hv : Good b v) (c : K) : Good b (c • v) := by
  obtain ⟨q,hq,rfl⟩ := hv
  exact ⟨c • q,fun I hi => by simp [hq I hi],by rw [up_smul,smul_sub]⟩

theorem drop_degree [Fintype A] (hs : Safe K (b+1)) (h : 2*b+1 ≤ Fintype.card A)
    {q : Vec A K} (hq : Below (b+1) q) (hv : Below (b+1) (up q - q)) : Below b q := by
  intro I hi
  by_cases he : I.card = b
  · refine incidence b univ q hs (by simpa) ?_ I (subset_univ _) he
    intro J _ hj
    simpa [up,hq J hj.ge] using hv J hj.ge
  exact hq I (by omega)

theorem Good.shift_mul [Fintype A] (hs : Safe K b) (h : 2*b ≤ Fintype.card A + 1)
    (hv : Good b v) (hd : Below b v) (i : A) : Good b (shift i v) := by
  obtain ⟨q,hq,rfl⟩ := hv
  refine ⟨shift i q,?_,by rw [shift_sub,shift_comm]⟩
  intro I hi
  unfold shift
  split
  · rename_i m
    cases b with
    | zero => exact hq _ (by omega)
    | succ b =>
      exact drop_degree hs (by omega) hq hd _ (by rw [card_erase_of_mem m]; omega)
  · rfl

theorem not_good [Fintype A] (hs : Safe K b) (h : 2*b ≤ Fintype.card A + 1) :
    ¬ Good b (base A K) := by
  rintro ⟨q,hq,e⟩
  induction b with
  | zero =>
    have hh := congrFun e ∅
    simp [up,base,hq ∅ (Nat.zero_le _)] at hh
  | succ b ih =>
    apply ih (hs.mono (by omega)) (by omega)
    apply drop_degree hs (by omega) hq
    rw [e]
    intro I hI
    simp [base,show I ≠ ∅ by intro he; simp [he] at hI]

end RadicalPC
