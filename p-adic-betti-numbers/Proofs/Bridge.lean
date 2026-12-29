module

public import Proofs.VisibleIndex
public import Proofs.TargetStructure

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical Affine

variable {Γ Q R : Type} [Group Γ] [Group Q] [Group R]

theorem quotient_map (π : Γ →* Q) (σ : Γ →* R) (hπ : Function.Surjective π)
    (hσ : Function.Surjective σ) (h : π.ker ≤ σ.ker) :
    ∃ f : Q →* R, Function.Surjective f ∧ ∀ g, f (π g) = σ g := by
  let E := MonoidHom.liftOfSurjective (G₃:=R) π hπ
  let f := E ⟨σ,h⟩
  have H : f.comp π = σ := congrArg Subtype.val (E.symm_apply_apply ⟨σ,h⟩)
  refine ⟨f,?_,DFunLike.congr_fun H⟩
  intro r
  obtain ⟨g,rfl⟩ := hσ r
  exact ⟨π g,DFunLike.congr_fun H g⟩

variable {p m N : ℕ} [hp : Fact p.Prime]

def grid_level (p m : ℕ) [Fact p.Prime] (hm : m ≤ N) : G p N →* G p m :=
  (quotient_map (Target.red N) (Target.red m) (Target.red_surjective _)
    (Target.red_surjective _) (Target.level_anti hm)).choose

theorem grid_onto (e : m ≤ N) : Function.Surjective (grid_level p m e) :=
  (quotient_map (Target.red N) (Target.red m) (Target.red_surjective _)
    (Target.red_surjective _) (Target.level_anti e)).choose_spec.1

theorem grid_red (e : m ≤ N) (g : Target p) :
    grid_level p m e (Target.red N g) = Target.red m g :=
  (quotient_map (Target.red N) (Target.red m) (Target.red_surjective _)
    (Target.red_surjective _) (Target.level_anti e)).choose_spec.2 g

structure Bridge (p m N : ℕ) [Fact p.Prime] (Q : Type) [Group Q] where
  out : G p N →* Q
  onto : Function.Surjective out
  via : Q →* G p m
  through : Function.Surjective via
  compat : ∀ g : Target p, via (out (Target.red N g)) = Target.red m g

theorem grid_period (p m : ℕ) [Fact p.Prime] : Period (a p m) (h p m) (p^m) := by
  intro i
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := (Submonoid.mem_powers_iff _ _).mp
      ((isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers.mpr hi)
    rw [h_pow,a_pow] at hj
    exact (ZMod.natCast_eq_zero_iff i _).mp (G.mk.inj hj).2.symm
  · rintro ⟨j,rfl⟩
    rw [pow_mul,a_period,one_pow]
    exact Subgroup.one_mem _

namespace Bridge

variable (B : Bridge p m N Q)

theorem horizontal : B.via (B.out (h p N)) = h p m := by
  simpa [Target.red,h] using B.compat ⟨1,0⟩

theorem vertical : B.via (B.out (a p N)) = a p m := by
  simpa [Target.red,a] using B.compat ⟨0,1⟩

theorem period : ∃ k, m ≤ k ∧ k ≤ N ∧
    Period (B.out (a p N)) (B.out (h p N)) (p^k) := by
  obtain ⟨d,hd,hd'⟩ := has_period (B.out (a p N)) (B.out (h p N))
    (pow_pos hp.out.pos N) (by rw [← map_pow,a_period,map_one])
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  refine ⟨k,?_,hk,hd'⟩
  apply (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp
  apply period_map B.via hd'
  rw [B.horizontal,B.vertical]
  exact grid_period p m

def basic {k : ℕ} (hm : m ≤ k) (hk : k ≤ N) : Bridge p m N (G p k) where
  out := grid_level p k hk
  onto := grid_onto hk
  via := grid_level p m hm
  through := grid_onto hm
  compat _ := by rw [grid_red,grid_red]

theorem basic_period {k : ℕ} (hm : m ≤ k) (hk : k ≤ N) :
    Period ((basic (p:=p) hm hk).out (a p N)) ((basic (p:=p) hm hk).out (h p N)) (p^k) := by
  have eh : grid_level p k hk (h p N) = h p k := by
    simpa [Target.red,h] using grid_red hk (Target.mk (p := p) 1 0)
  have ea : grid_level p k hk (a p N) = a p k := by
    simpa [Target.red,a] using grid_red hk (Target.mk (p := p) 0 1)
  simp only [basic,eh,ea]
  exact grid_period p k

theorem ker_unit (K : Type) [Field K] [NeZero (p : K)] :
    NeZero (Fintype.card B.out.ker : K) := by
  have H := B.out.ker.card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,card_G,← pow_add] at H
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow hp.out).mp H
  exact ⟨by rw [e,Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩

end Bridge
end PadicBetti.Covers
