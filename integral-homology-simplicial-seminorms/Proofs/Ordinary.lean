module

public import Proofs.Isometry

@[expose] public section

namespace ZeroSeminorm.Diagonal

open scoped Classical
noncomputable section

variable {E K : Type} [Group E] [Group K] {n : ℕ} {j : E →* K}
    {T : C E (n+3) → C K (n+3)} {S : C E (n+2) → C K (n+2)}

def algebraic (f : C E (n+1)) : Bar.C E n →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun x => f (Bar.unitTuple x))

theorem algebraic_gen {f : C E (n+1)} (hi : invariant f) (x) :
    algebraic f (Bar.gen x) = f x := by
  change Finsupp.linearCombination ℝ (fun x => f (Bar.unitTuple x))
    (Finsupp.single (Bar.normTuple x) (1:ℝ)) = _
  rw [Finsupp.linearCombination_single,one_smul]
  have he : Bar.unitTuple (Bar.normTuple x) = fun i => (x 0)⁻¹ * x i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Bar.unitTuple]
    · simp [Bar.unitTuple,Bar.normTuple]
  rw [he,hi]

theorem exact_packed {f : Bar.Co E (n+1)} {b : C E (n+1)} (hi : invariant b)
    (hd : d b = eval f) : f ∈ Exact (Bar.bd E n) := by
  have he (t : Fin (n+2) → E) : algebraic b (Bar.bd E n (Bar.gen t)) = f (Bar.gen t) := by
    rw [Bar.bd_gen,map_sum]
    simp only [map_smul,algebraic_gen hi,smul_eq_mul]
    exact congrFun hd t
  refine ⟨algebraic b,?_⟩
  have hh : (algebraic b).comp (Bar.bd E n).toLinearMap = f.toLinearMap := by
    apply Finsupp.lhom_ext
    intro a c
    have hc : Finsupp.single a c = (c • Chain.basis a : Bar.C E (n+1)) := by
      change Finsupp.single a c = c • Finsupp.single a (1:ℝ)
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [hc]
    change algebraic b (Bar.bd E n (c • Chain.basis a)) = f (c • Chain.basis a)
    rw [map_smul,map_smul,map_smul,← Bar.gen_unit,he]
  exact fun t => DFunLike.congr_fun hh t

theorem SectionLaws.up_exact (h : SectionLaws j T S) {x : Bar.Z E (n+2)}
    (hx : x.val ∈ Exact (Bar.bd E (n+1))) :
    (h.up x).val ∈ Exact (Bar.bd K (n+1)) := by
  obtain ⟨u,hu⟩ := hx
  let b : C E (n+2) := fun t => u ((signedAction E).alt (n+1) (Bar.gen t))
  have ha : alt b := by
    intro t σ
    simp only [b,signed_action,signed_perm,map_smul,smul_eq_mul]
  have hi : invariant b := fun a t => by simp only [b,Bar.gen_inv]
  have hd : d b = antisym x.val := by
    funext t
    change _ = x.val ((signedAction E).alt (n+2) (Bar.gen t))
    rw [← hu,← Bar.Averager.alt_bd,Bar.bd_gen,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl
  obtain ⟨_,hb,hb'⟩ := h.lift b ha hi
  exact exact_packed hb (by rw [h.up_eval,hb',hd])

def ordinaryZero {E : Type} [Group E] {n : ℕ} (u : Bar.HBound E n) :=
  ∃ x : Bar.Z E (n+1), (Bar.B E n).mkQ x = u ∧ x.val ∈ Exact (Bar.bd E n)

def hasSection (j : E →* K) (m : ℕ) :=
  ∃ R : Bar.HBound E m →L[ℝ] Bar.HBound K m, Function.LeftInverse ((Bar.pull j).lift m) R ∧
    (∀ x, ‖R x‖ = ‖x‖) ∧ (∀ x, ordinaryZero x → ordinaryZero (R x))

theorem section_of_laws (h : ∃ T S, SectionLaws (n:=n) j T S) : hasSection j (n+1) := by
  obtain ⟨_,_,h⟩ := h
  refine ⟨h.sectionMap,h.left_inverse,h.isometry,?_⟩
  rintro _ ⟨x,rfl,hx⟩
  exact ⟨h.up x,rfl,h.up_exact hx⟩

theorem isometric_section {J : I → Type} [∀ i, Group (J i)] (v : ∀ i, Double E →* J i)
    (hv : ∀ i, Function.Injective (v i)) (hm : ∀ i, Amalgam.almost (v i).range)
    (hn : 1 ≤ n) : hasSection ((star v).comp (embedding E)) (n+1) :=
  section_of_laws (star_extension v hv hm hn)

end
end ZeroSeminorm.Diagonal
