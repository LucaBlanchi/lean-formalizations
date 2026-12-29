module

public import Proofs.Compare
public import Proofs.UserGroup

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical Affine Construction
open scoped Topology

variable {p m N : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]
  {Q : Type} [Group Q] [Fintype Q]

namespace Bridge

variable (B : Bridge p m N Q) (n r : ℕ) (b w u v : ℤ_[p])

include B in
theorem order : (Fintype.card Q : ZMod (p^m)) = 0 := by
  have E := Subgroup.card_dvd_of_surjective B.via B.through
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,card_G] at E
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (dvd_mul_right _ _) E)

theorem measured :
    (bettiOne K (B.out.comp ((Target.red N).comp (assign n r b w u v))).ker : ZMod (p^m)) =
    1 + (Module.finrank K (Expr.sol (system p) (B.op K r b w u v)) : ZMod (p^m)) := by
  let : Fintype (system p) := (system_finite p).fintype
  let F := B.out ∘ images N r b w u v
  have eq : bettiOne K (B.out.comp ((Target.red N).comp (assign n r b w u v))).ker +
      Fintype.card Q = Module.finrank K (Expr.sol (system p) (Expr.trans K F)) +
      Fintype.card (Translators (system p) n) * Fintype.card Q + 1 :=
    formula' (system p) n K (marking r b w u v) (B.out.comp (Target.red N))
      (B.onto.comp (Covers.onto n r b w u v N))
  have E := congrArg (fun x : ℕ => (x : ZMod (p^m))) eq
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,B.order,mul_zero,add_zero] at E
  rw [add_comm]
  exact E

theorem standard_rank {k : ℕ} (hm : m ≤ k) (hk : k ≤ N) :
    Module.finrank K (Expr.sol (system p) ((basic hm hk).op K r b w u v)) =
      total K r b w u v k := by
  have E : (basic (p:=p) hm hk).out ∘ images N r b w u v = (Target.red k) ∘ marking r b w u v :=
    funext fun _ => grid_red hk _
  rw [op,E,regular_rank]

theorem measured_mod [NeZero (p : K)] :
    ∃ k, m ≤ k ∧
      (bettiOne K (B.out.comp ((Target.red N).comp (assign n r b w u v))).ker : ZMod (p^m)) =
      1 + (total K r b w u v k : ZMod (p^m)) := by
  obtain ⟨k,hm,hk,h⟩ := B.period
  exact ⟨k,hm,by rw [measured,B.same (basic hm hk) r b w u v h (basic_period hm hk),
    standard_rank]⟩

end Bridge

theorem cofinal {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] (U : ℕ → Subgroup D) (ho : ∀ i, IsOpen (U i : Set D))
    (hd : Antitone U) (hi : ⨅ i, U i = ⊥) (V : Subgroup D) (hv : IsOpen (V : Set D)) :
    ∃ i, U i ≤ V := by
  let C (i : ℕ) := (U i : Set D)ᶜ
  have hop (i : ℕ) : IsOpen (C i) := ((U i).isClosed_of_isOpen (ho i)).isOpen_compl
  have hcov : (V : Set D)ᶜ ⊆ ⋃ i, C i := by
    intro x h
    by_contra hn
    have H : x ∈ ⨅ i, U i := by
      apply Subgroup.mem_iInf.mpr
      intro i
      by_contra e
      exact hn (Set.mem_iUnion.mpr ⟨i,e⟩)
    rw [hi,Subgroup.mem_bot] at H
    exact h (H.symm ▸ V.one_mem)
  have hc : Directed (· ⊆ ·) C := by
    intro i j
    exact ⟨max i j,Set.compl_subset_compl.mpr (hd (le_max_left _ _)),
      Set.compl_subset_compl.mpr (hd (le_max_right _ _))⟩
  obtain ⟨i,e⟩ := hv.isClosed_compl.isCompact.elim_directed_cover C hop hcov hc
  exact ⟨i,Set.compl_subset_compl.mp e⟩

theorem any_cover [NeZero (p : K)] (n r : ℕ) (b w u v : ℤ_[p])
    (U : Subgroup (Target p)) [U.Normal] (ho : IsOpen (U : Set (Target p)))
    (e : U ≤ Target.levels p m) :
    ∃ k, m ≤ k ∧
      (bettiOne K (U.comap (assign n r b w u v)) : ZMod (p^m)) =
      1 + (total K r b w u v k : ZMod (p^m)) := by
  obtain ⟨N,hN⟩ := cofinal (Target.levels p) Target.level_open Target.level_anti
    Target.level_inf U ho
  obtain ⟨F,hF,h⟩ := quotient_map (Target.red (p:=p) N) (QuotientGroup.mk' U)
    (Target.red_surjective _) (QuotientGroup.mk'_surjective _) (by
      rw [QuotientGroup.ker_mk']; exact hN)
  obtain ⟨J,hJ,hj⟩ := quotient_map (QuotientGroup.mk' U) (Target.red (p:=p) m)
    (QuotientGroup.mk'_surjective _) (Target.red_surjective _) (by
      rw [QuotientGroup.ker_mk']; exact e)
  let B : Bridge p m N (Target p ⧸ U) := ⟨F,hF,J,hJ,fun g => by rw [h,hj]⟩
  have : Finite (Target p ⧸ U) := Finite.of_surjective _ hF
  let := Fintype.ofFinite (Target p ⧸ U)
  have eq : U.comap (assign n r b w u v) =
      (B.out.comp ((Target.red N).comp (assign n r b w u v))).ker := by
    ext x
    rw [Subgroup.mem_comap,MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.comp_apply]
    change _ ↔ F _ = _
    rw [h,← MonoidHom.mem_ker,QuotientGroup.ker_mk']
  rw [eq]
  exact B.measured_mod n r b w u v

end PadicBetti.Covers
