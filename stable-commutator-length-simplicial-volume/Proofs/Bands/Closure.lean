module
public import Proofs.Bands.Kill

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

variable {G H : Type} [Group G] [Group H]

lemma list_kill [Group.IsFinitelyPresented G] (s : List G) : Kill G s := by
  induction s with
  | nil =>
    refine ⟨G, inferInstance,inferInstance,MonoidHom.id _,injective_id,
      fun _ _ _ h => h, by simp,?_⟩
    exact fun _ _ q hq _ => ⟨q,hq,dual_ext (by simp)⟩
  | cons g s ih =>
    obtain ⟨K,gK,fK,i,hi,ai,zi,qi⟩ := ih
    obtain ⟨L,gL,fL,j,hj,aj,zj,qj⟩ := one_kill (i g)
    refine ⟨L,gL,fL,j.comp i,hj.comp hi,?_,?_,?_⟩
    · exact fun _ _ p h => aj _ p (ai _ _ h)
    · intro M _ p x hx
      rcases List.mem_cons.mp hx with rfl|hs
      · exact zj _ p _ (List.mem_singleton_self _)
      · exact zi _ (p.comp j) _ hs
    intro d hd q hq h0
    obtain ⟨u,hu,eu⟩ := qi _ hd q hq (fun x hx => h0 x (List.mem_cons_of_mem _ hx))
    have eg : u (atom (i g)) = 0 := by
      rw [← push_atom,← LinearMap.comp_apply,eu,h0 g List.mem_cons_self]
    obtain ⟨v,hv,ev⟩ := qj _ hd u hu (by simpa using eg)
    exact ⟨v,hv,by rw [push_comp,← LinearMap.comp_assoc,ev,eu]⟩

lemma attach_all [Group.IsFinitelyPresented G] (s : Set G) (hs : s.Finite)
    (test : ∀ (K : Type) [CommGroup K] (p : G →* K), (∀ x ∈ s, p x = 1) → p = 1) :
    ∃ (H : Type) (_ : Group H), Group.IsFinitelyPresented H ∧ Group.IsPerfect H ∧
      ∃ i : G →* H, Injective i ∧
        ∀ d : ℝ, 0 ≤ d → ∀ q : Dual G, QM d q → (∀ g ∈ s, q (atom g) = 0) →
          ∃ v : Dual H, QM d v ∧ v.comp (push i) = q := by
  classical
  obtain ⟨H,gH,fH,i,hi,a,z,p⟩ := list_kill hs.toFinset.toList
  refine ⟨H,gH,fH,perfect_of_abelian ?_,i,hi,?_⟩
  · intro K _ u
    exact a K u (test K _ (fun x hx => z K u x (by simpa using hx)))
  simpa using p

end DiagonalAmalgam.Bands
