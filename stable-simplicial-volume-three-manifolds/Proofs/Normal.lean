module

public import Proofs.Cosets

@[expose] public section

namespace JSJLocal

open Monoid Equiv

variable {A : Type} [Group A] [Finite A]

theorem finite_actions (n : ℕ) : Finite (Free A →* Perm (Fin n)) := by
  let eval := fun (ρ : Free A →* Perm (Fin n)) =>
    ((fun a : A => ρ (Coprod.inl a)), ρ (shift A 1))
  apply Finite.of_injective eval
  intro ρ σ h
  have H := congrArg Prod.snd h
  change ρ (shift A 1) = σ (shift A 1) at H
  refine Coprod.hom_ext (MonoidHom.ext fun a => congrFun (congrArg Prod.fst h) a) ?_
  apply MonoidHom.ext
  intro i
  change ρ (shift A i.toAdd) = σ (shift A i.toAdd)
  rw [shift_zpow, map_zpow, map_zpow, H]

omit [Finite A] in
theorem action_kernel (H : Subgroup (Free A)) [H.FiniteIndex] :
    ∃ n, ∃ ρ : Free A →* Perm (Fin n), ρ.ker ≤ H := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Free A ⧸ H)
  let α := MulAction.toPermHom (Free A) (Free A ⧸ H)
  refine ⟨n, e.permCongrHom.toMonoidHom.comp α, ?_⟩
  intro g hg
  change e.permCongrHom (α g) = 1 at hg
  have h : α g = 1 := e.permCongrHom.injective (hg.trans (map_one _).symm)
  have he := DFunLike.congr_fun h (↑(1 : Free A) : Free A ⧸ H)
  change (↑(g * 1) : Free A ⧸ H) = ↑(1 : Free A) at he
  simpa using QuotientGroup.eq.mp he.symm

theorem normal_tower (A : Type) [Group A] [Finite A] :
    ∃ N : ℕ → Subgroup (Free A), Antitone N ∧ (⨅ i, N i) = ⊥ ∧
      (∀ i, (N i).FiniteIndex ∧ (N i).Normal) ∧
      (∀ H : Subgroup (Free A), H.FiniteIndex → ∃ i, N i ≤ H) := by
  let α := Σ n : ℕ, Free A →* Perm (Fin n)
  let : ∀ n : ℕ, Finite (Free A →* Perm (Fin n)) := fun n => finite_actions n
  let : Nonempty α := ⟨⟨1, 1⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat α
  let N := fun i : ℕ => ⨅ j : Fin (i+1), (e j.val).2.ker
  have cof : ∀ H : Subgroup (Free A), H.FiniteIndex → ∃ i, N i ≤ H := by
    intro H hH
    obtain ⟨n, ρ, hρ⟩ := action_kernel H
    obtain ⟨i, hi⟩ := he ⟨n,ρ⟩
    refine ⟨i, (iInf_le (fun j : Fin (i+1) => (e j.val).2.ker) ⟨i, Nat.lt_succ_self _⟩).trans ?_⟩
    change (e i).2.ker ≤ H
    rw [hi]
    exact hρ
  refine ⟨N, ?_, ?_, ?_, cof⟩
  · intro i j hij
    apply le_iInf
    intro k
    exact iInf_le (fun l : Fin (j+1) => (e l.val).2.ker) ⟨k.val, by omega⟩
  · obtain ⟨H, _, hi, hs⟩ := fixed_point_tower (A := A) (θ := 0) zero_lt_one
    apply eq_bot_iff.mpr
    rw [← hi]
    apply le_iInf
    intro i
    obtain ⟨j, hj⟩ := cof _ (hs i).1
    exact (iInf_le N j).trans hj
  · intro i
    exact ⟨Subgroup.finiteIndex_iInf fun _ => inferInstance, by unfold N; exact Subgroup.normal_iInf_normal fun _ => inferInstance⟩

end JSJLocal
