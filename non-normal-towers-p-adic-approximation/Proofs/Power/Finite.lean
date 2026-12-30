module
public import Proofs.Power.Lift
public import Mathlib.GroupTheory.PGroup

@[expose] public noncomputable section
namespace NonNormalTower.Power
open Function Finset Filter
open scoped Classical

variable {G : Type} [Group G] {p i j : ℕ} {a b x y : G}

variable [Fact p.Prime] (hp : Powerful p G)
include hp
lemma lift (hx : x ∈ D p (i+1)) (n : ℕ) :
    ∃ c ∈ D p i, proj p n x = proj p n (c^p) := by
  induction n with
  | zero => exact ⟨1,Subgroup.one_mem _,by rw [one_pow,map_one,ker,D]; trivial⟩
  | succ n ih =>
    by_cases h : n ≤ i
    · exact ⟨1,Subgroup.one_mem _,by rw [one_pow,map_one,ker]; exact down _ (by omega) hx⟩
    obtain ⟨c,hc,e⟩ := ih
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1, by omega⟩
    have hh : (c^p)⁻¹*x ∈ D p (k+1) := by rw [← ker,map_mul,map_inv,e,inv_mul_cancel]
    obtain ⟨z,hz,hz'⟩ := root_step hp (approx_all hp k) hh
    refine ⟨c*z,Subgroup.mul_mem _ hc (down _ (by omega) hz),?_⟩
    rw [power_mul hp (approx_all hp k) c hz,map_mul,← hz',map_mul,map_inv,mul_inv_cancel_left]

omit hp in
lemma terminate {H : Type} [Group H] [Finite H] (hh : IsPGroup p H)
    (f : G →* H) : ∃ n, D p n ≤ f.ker := by
  have bySteps (m : ℕ) (H : Type) [Group H] [Finite H] (card : Nat.card H = m)
      (hh : IsPGroup p H) (f : G →* H) : ∃ n, D p n ≤ f.ker := by
    induction m using Nat.strong_induction_on generalizing H with
    | h m ih =>
      cases subsingleton_or_nontrivial H with
      | inl h => exact ⟨0,fun _ _ => Subsingleton.elim _ _⟩
      | inr h =>
        let C := Subgroup.center H
        have lt : Nat.card (H ⧸ C) < m := by
          rw [← card,C.card_eq_card_quotient_mul_card_subgroup]
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
            ((Subgroup.one_lt_card_iff_ne_bot C).mpr hh.bot_lt_center.ne') (Nat.card_pos (α := H ⧸ C))
        obtain ⟨n,hn⟩ := ih _ lt _ rfl (hh.to_quotient C) ((QuotientGroup.mk' C).comp f)
        have center : ∀ x ∈ D p n, f x ∈ C := fun x hx => (QuotientGroup.eq_one_iff _).mp (hn hx)
        have kill (r : ℕ) (hr : ∀ x ∈ D p n, f x ^ (p^r) = 1) : D p (n+r) ≤ f.ker := by
          clear hn
          induction r generalizing n with
          | zero =>
            intro z hz
            simpa using hr z hz
          | succ r ih' =>
            rw [show n+r.succ = n+1+r by omega]
            refine ih' (n+1) (fun z hz => center z (down p (by omega) hz)) ?_
            let K : Subgroup G := {
              carrier := {x | f x ∈ C ∧ f x ^ (p^r) = 1}
              one_mem' := by simp
              mul_mem' := by
                rintro a b ⟨ha,e⟩ ⟨hb,k⟩
                change f (a*b) ∈ C ∧ f (a*b) ^ (p^r) = 1
                have co : Commute (f a) (f b) := Subgroup.mem_center_iff.mp hb _
                rw [map_mul, co.mul_pow, e,k,one_mul]
                exact ⟨C.mul_mem ha hb,rfl⟩
              inv_mem' := by
                rintro a ⟨ha,e⟩
                exact ⟨by rw [map_inv];exact C.inv_mem ha, by rw [map_inv,inv_pow,e,inv_one]⟩ }
            have : K.Normal := by
              constructor
              rintro a ⟨ha,e⟩ b
              change f _ ∈ C ∧ f _ ^ _ = _
              rw [map_mul,map_mul,Subgroup.mem_center_iff.mp ha _,map_inv,mul_inv_cancel_right]
              exact ⟨ha,e⟩
            suffices sub : D p (n+1) ≤ K from fun z hz => (sub hz).2
            rw [D]
            apply Subgroup.normalClosure_le_normal
            rintro _ ⟨a,ha,rfl | ⟨b,rfl⟩⟩
            · exact ⟨by rw [map_pow]; exact C.pow_mem (center a ha) _,
                by rw [map_pow,← pow_mul,← pow_succ']; exact hr a ha⟩
            · have e : f (delta a b) = 1 := by
                rw [delta,map_mul,map_inv,map_mul,map_mul,Subgroup.mem_center_iff.mp (center a ha) _,
                  inv_mul_cancel]
              exact ⟨by rw [e];exact C.one_mem,by rw [e,one_pow]⟩
        obtain ⟨r,hr⟩ := IsPGroup.iff_card.mp hh
        exact ⟨_,kill r fun x _ => by rw [← hr];exact pow_card_eq_one'⟩
  exact bySteps _ H rfl hh f

lemma exact_powers [Finite G] (hg : IsPGroup p G) (hx : x ∈ D p i) :
    ∃ y : G, y^(p^i) = x := by
  induction i generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := terminate hg (MonoidHom.id G)
    obtain ⟨c,hc,e⟩ := lift hp hx k
    obtain ⟨y,rfl⟩ := ih hc
    refine ⟨y,?_⟩
    rw [pow_succ,pow_mul,eq_comm,← inv_mul_eq_one]
    rw [← inv_mul_eq_one,← map_inv,← map_mul,ker] at e
    exact hk e

end NonNormalTower.Power
