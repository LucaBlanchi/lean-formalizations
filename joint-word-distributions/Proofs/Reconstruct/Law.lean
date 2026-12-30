module
public import Proofs.Reconstruct.Filter

@[expose] public noncomputable section
namespace WordTests.Reconstruct
open Function
open scoped Classical commutatorElement

variable {G U : Type} [Group G] [Group U] [Finite G]
  {p r : ℕ} [Fact p.Prime]

omit [Finite G] in
theorem map_derived {f : U →* G} (hf : Surjective f) :
    (commutator U).map f = commutator G := by
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top,
    MonoidHom.range_eq_top.mpr hf]
  rfl

theorem indicator (exp : ∀ a : G, a ^ p = 1) (bound : Nat.card (commutator G) ≤ p^r)
    (D : Subgroup U) (le : D ≤ commutator U) (f : U →* G) :
    filt p r (fraction D f) = filt p r 1 * (if D ≤ f.ker then 1 else 0) := by
  have hp : p.Prime := Fact.out
  by_cases e : D ≤ f.ker
  · have size : Nat.card (D.map f) = 1 := Subgroup.card_eq_one.mpr ((D.map_eq_bot_iff (f := f)).mpr e)
    rw [fraction,size]; simp [e]
  have sub : D.map f ≤ commutator G := by
    refine le_trans (Subgroup.map_mono (f := f) le) ?_
    rw [commutator_def, Subgroup.map_commutator, commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  have pg : IsPGroup p (D.map f) := fun x => ⟨1,by
    rw [pow_one]
    exact Subtype.ext (by simpa using exp (x:G))⟩
  obtain ⟨d,h⟩ := IsPGroup.iff_card.mp pg
  have hr := (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (h ▸ (Subgroup.card_le_of_le sub).trans bound : p^d ≤ p^r)
  have hd : 0 < d := Nat.pos_of_ne_zero fun eq =>
    e ((D.map_eq_bot_iff (f := f)).mp (Subgroup.card_eq_one.mp (by simpa [eq] using h)))
  rw [fraction,h,Nat.cast_pow,filt_zero hp hd hr,ite_eq_right e,mul_zero]

variable {X Y I : Type} [Finite X] [Finite Y] [PartialOrder I] [Fintype I]

def mass (a : X → I) (i : I) := avg (fun x => if a x = i then (1:ℝ) else 0)

theorem tailMass (a : X → I) (i : I) :
    ∑ j ∈ over i, mass a j = avg (fun x => if i ≤ a x then 1 else 0) := by
  unfold mass
  rw [← avg_sum_comm (over i) (fun x j => if a x = j then 1 else 0)]
  apply avg_congr
  intro x
  rw [Finset.sum_ite_eq]
  simp [over]

theorem match_of_law (a : X → I) (b : Y → I)
    (h : ∀ i, avg (fun x => if i ≤ a x then 1 else 0) =
      avg (fun y => if i ≤ b y then 1 else 0)) (x : X) :
    ∃ y, a x = b y := by
  have e : mass a (a x) = mass b (a x) :=
    invert (fun i => by rw [tailMass,tailMass,h]) _
  by_contra! no
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have pos : 0 < mass a (a x) := by
    let := Nonempty.intro x
    rw [mass,avg_sum]
    exact div_pos (Finset.sum_pos' (fun y _ => by split <;> norm_num)
      ⟨x,Finset.mem_univ _,by simp⟩) (by exact_mod_cast Nat.card_pos)
  rw [e,mass,avg_sum] at pos
  simp [fun y => (no y).symm] at pos

end WordTests.Reconstruct
