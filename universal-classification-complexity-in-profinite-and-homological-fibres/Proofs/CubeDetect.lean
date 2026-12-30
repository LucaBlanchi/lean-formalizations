module

public import Proofs.CubeOrder
public import Proofs.CubePair

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
def Order {G : Type} [Group G] (n k : ℕ) (z : C G ℤ) :=
  Closed n z ∧ ∀ l : ℕ, (∃ y, bd ℤ (n+1) y = l • z) ↔ k ∣ l
variable {A G D M : Type} [CommGroup A] [Group G] [Group D] [AddCommGroup M]
  {n : ℕ} {f : Raw A M}

lemma cube_vanish (p : A →* G) (hp : ∀ a, p a = 1) (a b c e : A) :
    push ℤ p (cube a b c e) = 0 := by
  change (push ℤ p).toAddMonoidHom (box _ _ _ _ _) = _
  rw [box_post,push_simplex]
  have h : shiftK e (res p (simplex ℤ 4)) = 0 := by
    funext l
    by_cases hl : l.length = 4
    · obtain ⟨x,y,z,t,rfl⟩ : ∃ x y z t, l = [x,y,z,t] := by
        rcases l with _|⟨x,_|⟨y,_|⟨z,_|⟨t,_|l⟩⟩⟩⟩ <;> simp_all
      simp only [shiftK,k_cons,k_nil,res_apply,head,List.map_cons,List.map_nil,id_eq,hp,Pi.zero_apply]
      abel
    exact ((simplex_pure ℤ 4).res p).step_down _ _ _ hl
  unfold box; rw [h]; simp [shiftK]

lemma cube_order {k m : ℕ} (hk : k.Coprime 4) (hm : 1 < m)
    (i : A →* G) (x : G) (hx : ∀ a, x*i a = i (a^m)*x)
    (hp : Power A (AddCircle (1:ℚ)) 4) (a b c e : A)
    (g : Raw G (ZMod k)) (hg : Cycle 4 g) (he : box a b c e (res i g) = 4) :
    ∃ r : ℕ, Order 4 k (r • push ℤ i (cube a b c e)) := by
  let z := push ℤ i (cube a b c e)
  let S := LinearMap.range (bd (G:=G) ℤ 5)
  let y := S.mkQ z
  have ha (l : ℕ) : addOrderOf y ∣ l ↔ (∃ t, bd ℤ 5 t = l • z) := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,show l • y = S.mkQ (l • z) from (map_nsmul _ _ _).symm,
      Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; rfl
  have h0 : addOrderOf y ≠ 0 := by
    obtain ⟨t,ht⟩ := killed_cube i x m hx hp _ (cube_closed a b c e)
    have h := one_lt_pow₀ hm (by decide : (4:ℕ) ≠ 0)
    apply Nat.ne_of_gt; apply Nat.pos_of_dvd_of_pos _ (Nat.sub_pos_of_lt h)
    apply (ha _).mpr
    exact ⟨t,ht.trans (by rw [sub_eq_iff_eq_add,← succ_nsmul,Nat.sub_add_cancel h.le])⟩
  have hd : k ∣ addOrderOf y := by
    obtain ⟨t,ht⟩ := (ha _).mp (dvd_refl _)
    have hh := eval_bd (R:=ℤ) hg t
    have hu : eval ℤ g z = 4 := by
      have hh := eval_cube a b c e (hg.restr i)
      change eval ℤ (pre i g) _ = _ at hh
      rw [eval_pre,LinearMap.comp_apply] at hh
      exact hh.trans he
    rw [ht,map_nsmul,hu,nsmul_eq_mul] at hh
    apply hk.dvd_of_dvd_mul_right
    rw [← ZMod.natCast_eq_zero_iff]; simpa using hh
  obtain ⟨r,hr⟩ := hd
  have hr' : r ≠ 0 := right_ne_zero_of_mul (hr ▸ h0 : k*r ≠ 0)
  refine ⟨r,⟨by rw [map_nsmul,(push_closed (cube_closed _ _ _ _) i).1],
    by rw [map_nsmul,(push_closed (cube_closed _ _ _ _) i).2,smul_zero]⟩,?_⟩
  intro l
  rw [← mul_smul,← ha,hr]
  exact Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero hr')

end Chains
end ProfiniteFibres.Ordinary
