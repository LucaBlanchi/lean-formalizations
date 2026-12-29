module
public import Proofs.WindowTop
public import Proofs.RFProducts

@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

open Real

theorem close_count (D : Bits → Set Base) (x : Bits) (n : ℕ) :
    steps (small (letterMark (columns true) (D x))) n 1 =
      counts ((columns true).words D) x n := by
  rw [steps_count,counts,Columns.words]
  simp only [one_mul,mass,small_id]
  simp_rw [← real_mark _ _ (show (columns true).allowed = Set.univ from rfl)]
  simp [disp]

def Y (d : ℕ) : Set ℝ := {x | ∃ (G I : Type) (_ : Group G) (_ : Fintype I) (S : I → G),
   Fintype.card I = d ∧ Mark S ∧ Top S x ∧ Group.ResiduallyFinite G}

theorem concrete_Y {m : ℕ} [NeZero m] (hd : 10000000000 ≤ (m : ℝ)*65)
    (n : ℕ) (hn : 100*log ((m:ℝ)*65) ≤ (levels n).N) :
    ∃ a b, a < b ∧ b ≤ 4 * √((m:ℝ)*65) ∧ Icc a b ⊆ Y (m*65) := by
  let L := levels n
  obtain ⟨v,hv,hr,he⟩ := explicit_interval true L (d := (m:ℝ)*65) (c := m)
    (by linarith) hn (by linarith) (opt_cont m (by linarith))
  have H (x : Bits) : v x ∈ Y (m*65) ∧ v x ≤ 4 * √((m:ℝ)*65) := by
    let s := letterMark (columns true) (L.selection x)
    obtain ⟨hi,hj⟩ := real_distinct _ (L.selection x) (layout_realized true)
    have sm : Mark (small s) := small_mark _ hi hj (mark_sq _ _)
    have eq (t : ℝ) : res (small s) t 1 = t * green (counts ((columns true).words L.selection)) x t := by
      unfold res green
      simp only [s,close_count]
    have aux := top_formula sm (by simp [Letter]) hd (v := v x) (by simp_rw [eq]; exact hv x)
    have : Group.ResiduallyFinite (Subgroup.closure (range s)) := finite_ctrl n x
    exact ⟨⟨_,_,_,_,copies m (small s),by simp [Letter],copies_mark sm _,aux.1,free_rf⟩,aux.2⟩
  refine ⟨_,_,he,(H _).2,?_⟩
  rw [← hr]
  rintro _ ⟨x,rfl⟩
  exact (H x).1

theorem one_interval (m : ℕ) [NeZero m] (hd : 10000000000 ≤ (m : ℝ)*65) :
    ∃ a b, a < b ∧ b ≤ 4 * √((m:ℝ)*65) ∧ Icc a b ⊆ Y (m*65) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (100*log ((m:ℝ)*65))
  exact concrete_Y hd N (by simp [levels];linarith)


end
end SpectralRadii.Walk
