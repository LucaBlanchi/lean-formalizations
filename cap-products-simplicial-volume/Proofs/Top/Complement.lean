module

public import Proofs.Top.Parity

/-! Pair complementary powers of the binary generator on the explicit fundamental cycle. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

open CategoryTheory
open scoped Simplicial

variable {S : SSet} {k l : ℕ}

lemma power_all (a : cocycles F S 2) (k : ℕ) :
    ∃ b : cocycles F S (2*k),
      ∀ x, b.val x = ∏ j : Fin k, a.val (S.map (segment 2 (2*k) (2*j.val)).op x) := by
  by_cases p : 0 < k
  · obtain ⟨b,_,h⟩ := Projective.power a _ p
    exact ⟨b,h⟩
  have e : k = 0 := by omega
  subst k
  have q : Closed F (fun _ : S _⦋0⦌ => (1:F)) := by
    intro x
    simp;decide
  exact ⟨⟨fun _ => 1,q⟩,fun x => by simp⟩

lemma front_block (x : S _⦋2*(k+l)⦌) (j : Fin k) :
    S.map (segment 2 (2*k) (2*j.val)).op (front (2*k) x) =
    S.map (segment 2 (2*(k+l)) (2*(Fin.castAdd l j).val)).op x := by
  have e : segment 2 (2*k) (2*j.val) ≫ segment (2*k) (2*(k+l)) 0 =
      segment 2 (2*(k+l)) (2*(Fin.castAdd l j).val) := by
    ext i
    have : i.val < 3 := i.isLt
    change min (0+min (2*j.val+i.val) (2*k)) (2*(k+l)) = min (2*j.val+i.val) (2*(k+l))
    omega
  rw [front,←CategoryTheory.comp_apply,←Functor.map_comp,←op_comp,e]

lemma back_block (x : S _⦋2*(k+l)⦌) (j : Fin l) :
    S.map (segment 2 (2*l) (2*j.val)).op (back (2*l) x) =
    S.map (segment 2 (2*(k+l)) (2*(Fin.natAdd k j).val)).op x := by
  have e : segment 2 (2*l) (2*j.val) ≫ segment (2*l) (2*(k+l)) (2*(k+l)-2*l) =
      segment 2 (2*(k+l)) (2*(Fin.natAdd k j).val) := by
    ext i
    have : i.val < 3 := i.isLt
    change min (2*(k+l)-2*l+min (2*j.val+i.val) (2*l)) (2*(k+l)) =
        min (2*(k+j.val)+i.val) (2*(k+l))
    omega
  rw [back,←CategoryTheory.comp_apply,←Functor.map_comp,←op_comp,e]

lemma complementary (k l : ℕ) :
    ∃ a : cocycles F (singular (k+l)) (2*k), ∃ b : cocycles F (singular (k+l)) (2*l),
      ∑ w : Join.Letter (k+l), a.val (front (2*k) (Join.top w).down) *
        b.val (back (2*l) (Join.top w).down) = 1 := by
  obtain ⟨a,p⟩ := power_all (Lift.generator (k+l)) k
  obtain ⟨b,q⟩ := power_all (Lift.generator (k+l)) l
  refine ⟨a,b,?_⟩
  rw [←Join.triangle_sum (k+l)]
  refine sum_congr rfl fun w _ => ?_
  rw [p,q,Fin.prod_univ_add]
  simp only [front_block,back_block,Join.evaluation]

lemma nonzero_cap (k l : ℕ) :
    ∃ a : cocycles F (singular (k+l)) (2*k),
      evalCap ⊥ (Join.chain (k+l)) a (2*l) ≠ 0 := by
  obtain ⟨a,b,e⟩ := complementary k l
  let R := relations F (⊥ : (singular (k+l)).Subcomplex) (2*l)
  let f := R.liftQ (Finsupp.linearCombination F b.val) (Absolute.eval_closed b)
  have read (x) : f (classOf F ⊥ x) = b.val x := by
    change Finsupp.linearCombination F b.val (Finsupp.single x 1) = _
    rw [Finsupp.linearCombination_single,one_smul]
  let g := fun x : singular (k+l) _⦋2*(k+l)⦌ => a.val (front (2*k) x) * b.val (back (2*l) x)
  have t : f (evalCap ⊥ (Join.chain (k+l)) a (2*l)) =
      Finsupp.linearCombination F g (Join.chain (k+l)) := by
    rw [lc_eval]
    unfold evalCap readBack word
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,read,g,smul_eq_mul,mul_assoc]
  have z : Finsupp.linearCombination F g (Join.chain (k+l)) = 1 := by
    simpa only [Join.chain,map_sum,Finsupp.linearCombination_single,one_smul,g] using e
  refine ⟨a,fun u => ?_⟩
  rw [u,map_zero,z] at t
  exact zero_ne_one t

end CapVolume.Top
