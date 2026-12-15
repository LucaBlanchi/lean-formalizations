module

public import Matrices.QuarticD4

@[expose] public section

namespace Matrices.Quartic
open Polynomial
noncomputable section

theorem dihedral_not_full {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = 4) (h : Dihedral f) :
    ¬FullSymmetric 4 (f.map (Int.castRingHom ℚ)) := by
  classical
  rintro ⟨g,he,hg⟩
  have heq : g = fun _ => f :=
    funext fun i => Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (he i)
  subst g
  obtain ⟨t,u,w,hi,hr,_⟩ := h
  obtain ⟨a,ha,ht⟩ := hg
  let v : Fin 1 → Fin 4 → RootField f := fun _ i => (![u,-u,w,-w] i + (t : RootField f))/4
  have hv : Function.Injective (v 0) := by
    intro i j hh
    exact hi (add_right_cancel ((div_left_inj' (by norm_num : (4:RootField f) ≠ 0)).mp hh))
  have hs : DistinctRoots (k := fun _ : Fin 1 => 4) (fun _ => f) v := by
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ h'
      have h₀ : i = k := Subsingleton.elim _ _
      subst k
      exact congrArg (Sigma.mk i) (hv h')
    · exact fun _ i => hr i
  obtain ⟨e,he'⟩ := root_relabel (fun _ => hd) hs ha (fun _ => hm) 0
  let σ : Fin 1 → Equiv.Perm (Fin 4) := fun _ => Equiv.swap (e 0) (e 2)
  have hh : σ ∈ rootAction a := ht.symm ▸ Subgroup.mem_top σ
  obtain ⟨τ,hτ⟩ := hh
  have h₀ : τ (v 0 0) = v 0 2 := by rw [he',he',hτ];simp [σ]
  have h₁ : τ (v 0 1) = v 0 1 := by
    rw [he',hτ]
    simp [σ,Equiv.swap_apply_of_ne_of_ne (show e 1 ≠ e 0 from e.injective.ne (by decide))
      (show e 1 ≠ e 2 from e.injective.ne (by decide))]
  have hsum : v 0 0 + v 0 1 = (t:RootField f)/2 := by simp [v];ring
  have h' := congrArg τ hsum
  rw [map_add,h₀,h₁,map_div₀,map_intCast,map_ofNat,← hsum] at h'
  exact (by decide : (2:Fin 4) ≠ 0) (hv (add_right_cancel h'))

end
end Matrices.Quartic
