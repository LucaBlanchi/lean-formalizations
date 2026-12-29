module

public import Proofs.JointPump

/-! Several bases. Specialization by a positive integral linear map
reflecting all additive relations that end at one of the targets. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter Finset

variable {d m : ℕ} {a : ℕ → Fin d → ℕ} {w : Fin d → ℕ}

def totalDeg (x : Fin d → ℕ) := ∑ i, x i
def linear (w x : Fin d → ℕ) := ∑ i, w i * x i

def Independent (a : ℕ → Fin d → ℕ) (m : ℕ) :=
  ∀ j, 0 < j → j < m → a j ∉ AddSubmonoid.closure (a '' Set.Iio j)

def output (x v : Fin d → ℕ) := ∏ i, x i ^ v i

def VectorEmits (a : ℕ → Fin d → ℕ) (m : ℕ) (x : Fin d → ℕ) (r : ℕ) :=
  ∃ b, Chain b r ∧ ∀ j < m, Holds b r (output x (a j))

def jointVector (a : ℕ → Fin d → ℕ) (m : ℕ) (x : Fin d → ℕ) : ℕ := by
  classical
  exact if h : ∃ r, VectorEmits a m x r then Nat.find h else 0

def vectorGap (a : ℕ → Fin d → ℕ) (m : ℕ) (x : Fin d → ℕ) (B : ℕ) :=
  ∀ j, 0 < j → j < m → jointVector a j x + B < length (output x (a j))

lemma linear_add (w x y : Fin d → ℕ) : linear w (x+y) = linear w x + linear w y := by
  simp [linear,mul_add,sum_add_distrib]

lemma weighted (w x : Fin d → ℕ) (n : ℕ) :
    output (fun i => n^w i) x = n ^ linear w x := by
  simp only [output,←pow_mul,prod_pow_eq_pow_sum,linear]

lemma positive_totalDeg {x : Fin d → ℕ} (h : x ≠ 0) : 0 < totalDeg x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact (Nat.pos_of_ne_zero hi).trans_le
    (single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i))

lemma code_lt {M : ℕ} (_h : 0 < M) (x : Fin d → Fin M) : code M x < M^d := by
  induction d with
  | zero => simp [code]
  | succ d ih =>
    rw [code_succ,pow_succ']
    have hh := Nat.mul_le_mul_left M (ih (fun i : Fin d => x i.succ))
    rw [Nat.mul_succ] at hh
    have := (x 0).isLt
    omega

lemma grade {M : ℕ} (x : Fin d → ℕ) (h : totalDeg x < M) :
    ∃ z : Fin d → Fin M, (∀ i, (z i).val = x i) ∧
      linear (fun i : Fin d => M^d + M^i.val) x = M^d*totalDeg x + code M z := by
  let z (i : Fin d) : Fin M := ⟨x i,lt_of_le_of_lt (single_le_sum (f:=x)
    (fun _ _ => Nat.zero_le _) (mem_univ i)) h⟩
  refine ⟨z,fun _ => rfl,?_⟩
  simp only [linear,add_mul,sum_add_distrib,totalDeg,mul_sum,code,z]

lemma reflects {M : ℕ} (x y : Fin d → ℕ) (h : totalDeg x < M)
    (e : linear (fun i : Fin d => M^d + M^i.val) x =
      linear (fun i : Fin d => M^d + M^i.val) y) : x = y := by
  have pm : 0 < M := by omega
  obtain ⟨z,hz,g⟩ := grade x h
  have low : M^d*totalDeg y ≤ linear (fun i : Fin d => M^d + M^i.val) y := by
    simp only [linear,add_mul,sum_add_distrib,totalDeg,mul_sum]
    exact Nat.le_add_right _ _
  have lt := code_lt pm z
  have yb : totalDeg y < M := by
    by_contra! hle
    rw [← e,g] at low
    have := Nat.mul_le_mul_left (M^d) (show totalDeg x + 1 ≤ totalDeg y by omega)
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨u,hu,gg⟩ := grade y yb
  rw [g,gg,add_comm,add_comm _ (code M u)] at e
  have eq := congrArg (· % M^d) e
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
    Nat.mod_eq_of_lt (code_lt pm u)] at eq
  have ze := code_inj le_rfl pm eq
  subst u
  exact funext fun i => (hz i).symm.trans (hu i)

lemma specialize (a : ℕ → Fin d → ℕ) (m : ℕ) (h : Independent a m)
    (pos : ∀ j < m, a j ≠ 0) :
    ∃ w : Fin d → ℕ, (∀ i, 0 < w i) ∧ (∀ j < m, 0 < linear w (a j)) ∧
      ObstructionFree (fun j => linear w (a j)) m := by
  let M := (range m).sup (fun i => totalDeg (a i)) + 1
  let w (i : Fin d) := M^d + M^i.val
  have pm : 0 < M := Nat.succ_pos _
  have hw (i : Fin d) : 0 < w i := by unfold w; positivity
  refine ⟨w,hw,?_,?_⟩
  · intro j hj
    have tr := positive_totalDeg (pos j hj)
    exact tr.trans_le (sum_le_sum (fun i _ => Nat.le_mul_of_pos_left _ (hw i)))
  intro j hj hjm bad
  let Q (n : ℕ) := ∃ y ∈ AddSubmonoid.closure (a '' Set.Iio j), n = linear w y
  have lift (n : ℕ) (hn : n ∈ Generated (fun k => linear w (a k)) j) : Q n := by
    induction hn using AddSubmonoid.closure_induction with
    | mem u hu =>
      obtain ⟨k,hk,rfl⟩ := hu
      exact ⟨a k,AddSubmonoid.subset_closure ⟨k,hk,rfl⟩,rfl⟩
    | zero => exact ⟨0,AddSubmonoid.zero_mem _,by simp [linear]⟩
    | add n l _ _ hx hy =>
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      exact ⟨u+v,AddSubmonoid.add_mem _ hu hv,(linear_add _ _ _).symm⟩
  obtain ⟨v,hv,eq⟩ := lift _ bad
  have ht : totalDeg (a j) < M :=
    Nat.lt_succ_of_le (le_sup (f:=fun i => totalDeg (a i)) (mem_range.mpr hjm))
  exact h _ hj hjm ((reflects _ _ ht eq).symm ▸ hv)

end PolyPowers
