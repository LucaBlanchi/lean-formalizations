module
public import Proofs.State

@[expose] public section
noncomputable section
namespace Cheeger.Code
open Stacks Classical Finset
variable (D : Code)

def Clique (C : Finset ℕ) := ∀ i ∈ C, ∀ j ∈ C, i ≠ j → D.allow ((j:ℤ)-i)

theorem time_pow (n : ℕ) (s : State) :
    (D.time^n).val s = {s with z := s.z + n} := by
  induction n with
  | zero => change s = _; simp
  | succ n ih =>
    rw [pow_succ']
    change advance ((D.time^n).val s) = _
    rw [ih]
    simp [advance,add_assoc]

def flag (b : Bool) (g : D.group) : ℝ :=
  if pops D.edge (D.atZero g).stack ((D.atZero g).z,b) then 1 else 0

theorem flag_pos (b : Bool) (g : D.group) : 0 ≤ D.flag b g := by
  unfold flag; split <;> simp

theorem cover (g : D.group) : 1 ≤ D.flag false g + D.flag true (D.light*g) := by
  by_cases h : pops D.edge (D.atZero g).stack ((D.atZero g).z,false)
  · rw [flag,ite_eq_left h]; exact le_add_of_nonneg_right (D.flag_pos _ _)
  let s := D.atZero g
  have hn : ¬pops D.edge (step D.edge (s.z,false) s.stack) (s.z,true) := by
    intro he
    have e := both D.swap (after (D.enabled g) _) (pushed h) he (by simp)
    exact D.ir (by simpa [edge,s] using e)
  have he : pops D.edge (D.atZero (D.light*g)).stack ((D.atZero (D.light*g)).z,true) := pushed hn
  simp only [flag,ite_eq_right h,ite_eq_left he,zero_add,le_refl]

def possible (g : D.group) (j : ℕ) :=
  ∃ b : Bool, pops D.edge (D.atZero g).stack ((D.atZero g).z+j,b)

theorem flags (g : D.group) (j : ℕ) :
    D.flag false (D.time^j*g) + D.flag true (D.time^j*g) =
      if D.possible g j then 1 else 0 := by
  have e : D.atZero (D.time^j*g) = {D.atZero g with z := (D.atZero g).z+j} :=
    D.time_pow j (D.atZero g)
  simp only [flag,e,possible,Bool.exists_bool]
  split_ifs with h k r <;> try simp_all
  have he := both D.swap (D.enabled g) h k (by simp)
  exact (D.ir (by simpa [edge] using he)).elim

theorem cost {θ : ℝ} (bound : ∀ n : ℕ, ∀ C : Finset ℕ, C ⊆ range n →
    D.Clique C → (C.card : ℝ) ≤ n * θ + 1) (F : Finset D.group) (hf : F.Nonempty) :
    (1-θ)/2 ≤ ratio D.time D.light F := by
  apply lower_estimate _ _ _ _ _ (D.flag_pos false) (D.flag_pos true) D.cover _ _ hf
  intro g n
  simp only [prefixSum,flags,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply bound n _ (filter_subset _ _)
  intro i hi j hj ne
  obtain ⟨b,hb⟩ := (mem_filter.mp hi).2
  obtain ⟨c,hc⟩ := (mem_filter.mp hj).2
  have e := both D.swap (D.enabled g) hb hc (by simp [ne])
  simpa [edge] using e

end Cheeger.Code
