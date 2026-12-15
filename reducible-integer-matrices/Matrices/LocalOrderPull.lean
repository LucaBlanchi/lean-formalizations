module

public import Matrices.LocalOrderConductor

@[expose] public section

namespace Matrices.LocalOrder.Completion
noncomputable section

open Finset Module
variable {p a d k : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [CommRing B]
    [Algebra ℤ_[p] B] (D : Completion p d O B) (P : PowerOrder O k)

def pull (H : Submodule ℤ_[p] (Fin a → B)) : Submodule ℤ (Fin a → O) :=
  (H.restrictScalars ℤ).comap D.entry

theorem entry_smul (t : O) (x : Fin a → O) : D.entry (t • x) = D.f t • D.entry x :=
  funext fun i => map_mul D.f t (x i)

theorem pull_power {H : Submodule ℤ_[p] (Fin a → B)} {s : ℕ}
    (hs : ∀ x : Fin a → B,(p^s:ℕ) • x ∈ H) (x : Fin a → O) : (p^s:ℕ) • x ∈ D.pull H := by
  change D.entry _ ∈ H
  rw [map_nsmul]
  exact hs _

theorem pull_index {H : Submodule ℤ_[p] (Fin a → B)} {s : ℕ}
    (hs : ∀ x : Fin a → B,(p^s:ℕ) • x ∈ H) :
    ∃ i : ℕ,(D.pull H).toAddSubgroup.index = p^i := by
  let : Module.Free ℤ O := Module.Free.of_basis D.b
  let : Module.Finite ℤ O := Module.Finite.of_basis D.b
  have he : (nsmulAddMonoidHom (α := Fin a → O) (p^s)).range ≤ (D.pull H).toAddSubgroup := by
    rintro _ ⟨x,rfl⟩
    exact D.pull_power hs x
  have hi := AddSubgroup.index_dvd_of_le he
  rw [AddSubgroup.index_range_nsmul,← pow_mul] at hi
  obtain ⟨i,_,h⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hi
  exact ⟨i,h⟩

theorem approx_mem {H : Submodule ℤ_[p] (Fin a → B)} {s : ℕ}
    (hs : ∀ x : Fin a → B,(p^s:ℕ) • x ∈ H) {x : Fin a → B} (hx : x ∈ H) :
    ∃ z ∈ D.pull H,∃ y : Fin a → B,x = D.entry z + (p^s:ℕ) • y := by
  obtain ⟨z,y,he⟩ := D.entry_approx x s
  exact ⟨z,show D.entry z ∈ H from by rw [he] at hx; simpa using H.sub_mem hx (hs y),y,he⟩

theorem pull_span {H : Submodule ℤ_[p] (Fin a → B)} {s : ℕ}
    (hs : ∀ x : Fin a → B,(p^s:ℕ) • x ∈ H) (h : D.IsLattice P H) :
    Submodule.span O (D.pull H : Set (Fin a → O)) = ⊤ := by
  let L := Submodule.span O (D.pull H : Set (Fin a → O))
  have aux (x) (hx : x ∈ Submodule.span B (H : Set (Fin a → B))) :
      ∃ z ∈ L,∃ y : Fin a → B,x = D.entry z + (p^s:ℕ) • y := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,hz,g⟩ := D.approx_mem hs hx
      exact ⟨z,Submodule.subset_span hz,g⟩
    | zero => exact ⟨0,L.zero_mem,0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu,w,rfl⟩ := hx
      obtain ⟨v,hv,z,rfl⟩ := hy
      exact ⟨u+v,L.add_mem hu hv,w+z,by rw [map_add,smul_add,add_add_add_comm]⟩
    | smul b x _ hx =>
      obtain ⟨u,hu,w,he⟩ := hx
      obtain ⟨t,z,hb⟩ := D.approx b s
      refine ⟨t • u,L.smul_mem t hu,z • D.entry u + b • w,?_⟩
      rw [D.entry_smul,he,smul_add,smul_add,smul_comm b (p^s:ℕ),← add_assoc]
      congr 1
      rw [← smul_assoc,← add_smul,hb]
  apply top_unique
  intro x _
  obtain ⟨u,hu,w,he⟩ := aux (D.entry x) (by rw [h.2]; trivial)
  obtain ⟨z,hz⟩ := D.entry_reflect (x-u) (s := s) ⟨w,by rw [map_sub,he,add_sub_cancel_left]⟩
  have hr : x-u ∈ L := by rw [hz]; exact Submodule.subset_span (D.pull_power hs z)
  simpa using L.add_mem hr hu

theorem pull_local {H : Submodule ℤ_[p] (Fin a → B)} (h : D.IsLattice P H) :
    P.IsLocal p (D.pull H) := by
  obtain ⟨_,hs⟩ := D.contains_power P h
  refine ⟨D.pull_index hs,?_,D.pull_span P hs h⟩
  intro x hx
  change D.entry (P.θ • x) ∈ H
  rw [entry_smul]
  exact h.1 _ hx

theorem pull_inclusion {H J : Submodule ℤ_[p] (Fin a → B)}
    (h : D.IsLattice P H) (j : D.IsLattice P J) (he : D.pull H ≤ D.pull J) : H ≤ J := by
  obtain ⟨l,hl⟩ := D.contains_power P h
  obtain ⟨r,hr⟩ := D.contains_power P j
  have hh (x : Fin a → B) : (p^(l+r):ℕ) • x ∈ H := by rw [pow_add,mul_smul]; exact hl _
  intro x hx
  obtain ⟨z,hz,w,rfl⟩ := D.approx_mem hh hx
  apply J.add_mem (he hz)
  rw [add_comm l,pow_add,mul_smul]
  exact hr _

end
end Matrices.LocalOrder.Completion
