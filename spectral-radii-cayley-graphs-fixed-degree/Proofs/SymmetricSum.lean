module
public import Proofs.TreeStrip

@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
def symY (d : ℕ) : Set ℝ := {x | ∃ (G I : Type) (_ : Group G) (_ : Fintype I) (S : I → G),
   Fintype.card I = d ∧ Sym S ∧ Top S x ∧ Group.ResiduallyFinite G}

theorem add_symY (i j : ℕ) (x y : ℝ) (hx : x ∈ symY i) (hy : y ∈ symY j) : x+y ∈ symY (i+j) := by
  obtain ⟨G,I,_,_,S,hi,hs,ha,hG⟩ := hx
  obtain ⟨H,J,_,_,T,hj,ht,hb,hH⟩ := hy
  exact ⟨_,_,_,_,cart S T,by simp [hi,hj],cart_sym hs ht,add_sym_top hs ht ha hb,inferInstance⟩

theorem zero_symY : (0:ℝ) ∈ symY 0 := by
  let S : Empty → Unit := Empty.elim
  obtain ⟨x,hx⟩ := top_exists S
  have eq : x = 0 := le_antisymm (hx.2 ⟨le_rfl,fun n => by simpa using steps_bound S n 1⟩) hx.1.1
  refine ⟨_,_,_,_,S,by simp,⟨?_,?_,?_,?_⟩,eq ▸ hx,inferInstance⟩
  · intro i;cases i
  · intro i;cases i
  · intro i;cases i
  · exact top_unique fun g _ => by rw [Subsingleton.elim g 1];exact Subgroup.one_mem _

theorem times_symY {i : ℕ} {x : ℝ} (h : x ∈ symY i) (j : ℕ) : (j:ℝ)*x ∈ symY (j*i) := by
  induction j with
  | zero => simpa using zero_symY
  | succ j ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul (j:ℝ),one_mul]
    exact add_symY _ _ _ _ ih h

theorem unit_symY (k : ℕ) : (k : ℝ) ∈ symY k := by
  have h : (1:ℝ) ∈ symY 1 := by
    obtain ⟨G,I,_,_,S,hi,hs,ha,hG⟩ := single
    exact ⟨G,I,_,_,S,hi,hs.sym,ha,hG⟩
  simpa using times_symY h k

end
end SpectralRadii.Walk
