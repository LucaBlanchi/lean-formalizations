module
public import Proofs.Slices
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter Topology
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Filter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {P : Pattern J}


variable (l : LinearForms F m)
include l
theorem LinearForms.mass :
    Tendsto (fun n => density (m n)) F (𝓝 1) := by
  simpa only [base_val] using l.lin _ base_valid

theorem LinearForms.mean (j : J) :
    Tendsto (fun n => 𝔼 x, m n j x) F (𝓝 1) := by
  have e (n) : val (alone base j) (m n) = 𝔼 x, m n j x := by
    rw [val,pair_mean]
    simp [alone_eq,one_copy]
  simpa only [e] using l.lin _ (valid_alone base_valid j)

def mask (m : ∀ n, Family J (X n)) (T : Finset J) (n : ℕ) (j : J) :=
  if j ∈ T then m n j else fun _ => (1:ℝ)

omit [∀ n, Nonempty (X n)] in theorem LinearForms.masked (T : Finset J) : LinearForms F (mask m T) := by
  refine ⟨fun n i x => ?_,fun n i => ?_,fun P p => ?_⟩
  · unfold mask; split
    · exact l.nn _ _ _
    exact zero_le_one
  · unfold mask; split
    · exact l.face _ _
    exact fun _ _ => rfl
  let Q : Pattern J := fun i => if i ∈ T then P i else ∅
  have v : Valid Q := by
    intro i S h
    by_cases b : i ∈ T
    · exact p i S (by simpa [Q,b] using h)
    simp [Q,b] at h
  convert l.lin Q v using 1
  ext n
  apply expect_congr rfl
  intro z _
  apply prod_congr rfl
  intro i _
  by_cases b : i ∈ T <;> simp [copies,Q,mask,b]

omit [∀ n, Nonempty (X n)] in theorem LinearForms.off (j : J) : LinearForms F (fun n => update (m n) j (fun _ => 1)) := by
  have h : (fun n => update (m n) j (fun _ => 1)) = mask m (univ.erase j) := by
    funext n i
    by_cases b : i = j <;> simp [mask,b]
  rw [h]; exact l.masked _

theorem LinearForms.second (j : J) :
    Tendsto (fun n => 𝔼 x, m n j x * (slice (m n) j x)^2) F (𝓝 1) := by
  have h (n) := second_mean (m n) _ (l.face n j)
  simp only [update_eq_self] at h
  simpa only [h] using l.lin _ (valid_step base_valid j)

theorem LinearForms.first (j : J) :
    Tendsto (fun n => 𝔼 x, m n j x * slice (m n) j x) F (𝓝 1) := by
  have h (n) := first_mean (m n) _ (l.face n j)
  simp only [update_eq_self] at h
  simpa only [h] using l.mass

theorem LinearForms.var (j : J) :
    Tendsto (fun n => 𝔼 x, m n j x * (slice (m n) j x - 1)^2) F (𝓝 0) := by
  have h := ((l.second j).sub ((l.first j).const_mul 2)).add (l.mean j)
  norm_num at h
  convert h using 1
  funext n
  simp only [mul_expect,← expect_sub_distrib,← expect_add_distrib]
  exact expect_congr rfl fun _ _ => by ring

omit l in theorem same_slice {Y : Type} [Fintype Y] (m : Family J Y) (j : J) (g) :
    slice (update m j g) j = slice m j := by
  ext x
  simp only [slice,changed]

theorem LinearForms.var' (j : J) :
    Tendsto (fun n => 𝔼 x, (slice (m n) j x - 1)^2) F (𝓝 0) := by
  simpa only [same_slice,update_self,one_mul] using (l.off j).var j
end SimplexRemoval.Box
