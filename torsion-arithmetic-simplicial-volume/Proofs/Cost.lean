module

public import Proofs.Normalize

@[expose] public section
open Matrix
namespace BoundaryMinors
variable {F X : Type*} {I : Type} [Fintype I] {p N : ℕ} [hp : Fact p.Prime]
    {B : Matrix X F ℤ} {s : I → X} {w : X → ℤ}

theorem reduction (e : Least B w (ZMod p) N) (x : I → ℤ_[p]) (v : Fundamental B w s x) :
    ∃ S : Finset I, N ≤ S.card ∧ (∑ i ∈ S, ‖x i‖ = S.card) ∧
      Fundamental B w (fun i : S => s i) (fun i : S => PadicInt.toZMod (x i)) := by
  let S := Finset.univ.filter (fun i => PadicInt.toZMod (x i) ≠ 0)
  have r := (v.map PadicInt.toZMod).retain (S:=S) (by simp [S])
  refine ⟨S,by simpa using e.2 _ _ r,?_,r⟩
  rw [Finset.sum_congr rfl (g:=fun _ => (1:ℝ))
      (fun i hi => unit_norm (Finset.mem_filter.mp hi).2)]
  simp [S]

theorem integral_lower (e : Least B w (ZMod p) N) :
    Lower B w ℤ_[p] (N:ℝ) := by
  intro I _ s x v
  obtain ⟨S,n,eq,_⟩ := reduction e x v
  calc
    _ ≤ (S.card:ℝ) := by exact_mod_cast n
    _ = _ := eq.symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun i _ _ => norm_nonneg _)

theorem rational_lower {c : ℝ} (e : Lower B w ℤ_[p] c) (l : c ≤ (p:ℝ)) :
    Lower B w ℚ_[p] c := by
  intro I _ s x v
  by_cases small : ∀ i, ‖x i‖ ≤ 1
  · let z : I → ℤ_[p] := fun i => ⟨x i, small i⟩
    have h : Fundamental B w s z := Fundamental.pull PadicInt.Coe.ringHom
      (fun _ _ h => PadicInt.ext h) v
    exact e _ _ h
  obtain ⟨i,hi⟩ := not_forall.mp small
  exact l.trans ((large_norm _ (not_le.mp hi)).trans
    (Finset.single_le_sum (f:=fun i => ‖x i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)))

theorem attain_of_lower (b : Lower B w ℤ_[p] (N:ℝ)) (l : N ≤ p)
    (x : I → ℤ_[p]) (v : Fundamental B w s x) (t : Fintype.card I = N) :
    Optimum B w ℤ_[p] (N:ℝ) ∧ Optimum B w ℚ_[p] (N:ℝ) := by
  have u : Lower B w ℚ_[p] (N:ℝ) := rational_lower (p:=p) b (by exact_mod_cast l)
  have a : ∑ i, ‖x i‖ = (N:ℝ) := by
    refine le_antisymm ?_ (b s x v)
    calc
      _ ≤ ∑ _i : I, (1:ℝ) := Finset.sum_le_sum fun i _ => PadicInt.norm_le_one _
      _ = _ := by simp [t]
  exact ⟨⟨b,I,‹_›,s,x,v,a⟩,⟨u,I,‹_›,s,_,v.map PadicInt.Coe.ringHom,a⟩⟩

theorem attain (e : Least B w (ZMod p) N) (l : N ≤ p)
    (x : I → ℤ_[p]) (v : Fundamental B w s x) (t : Fintype.card I = N) :
    Optimum B w ℤ_[p] (N:ℝ) ∧ Optimum B w ℚ_[p] (N:ℝ) :=
  attain_of_lower (integral_lower e) l x v t

end BoundaryMinors
