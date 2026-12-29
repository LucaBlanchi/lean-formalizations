module

public import Proofs.Bond
public import Proofs.Primitive

@[expose] public section

namespace ZeroSeminorm.Diagonal.Amalgam.Bond

open Finset
open scoped Classical BigOperators
noncomputable section

variable {E G : Type} [Group E] [Group G] {e : E →* G} {A : Subgroup E} {n : ℕ}
    (B : Bond e A) {f : C E n}

def glue (f : C E n) : C G n := fun t => ∑ᶠ p : Centers B.parts, B.term f (frame p t)

theorem glue_alt (ha : alt f) : alt (B.glue f) := by
  intro t σ
  unfold glue
  rw [mul_finsum]
  exact congrArg finsum (funext fun p => B.term_alt ha (frame p t) σ)

theorem glue_inv (hi : invariant f) : invariant (B.glue f) := by
  intro g t
  unfold glue
  symm
  let m : Equiv.Perm (Centers B.parts) := MulAction.toPerm g
  apply finsum_eq_of_bijective m m.bijective
  intro p
  have he : (↑(m p).out : Centers B.parts) = ↑(g*p.out) := by
    calc
      _ = m p := QuotientGroup.out_eq' _
      _ = g • (↑p.out : Centers B.parts) := by rw [QuotientGroup.out_eq'];rfl
      _ = _ := rfl
  have hh := QuotientGroup.eq.mp he
  have hh := (show ∀ x ∈ B.parts false, x ∈ e.range from fun x h => B.ran.symm ▸ h) _ hh
  obtain ⟨a,ha⟩ := hh
  have h : frame (m p) (fun k => g*t k) = fun k => e a * frame p t k := by
    funext k
    simp [frame,shift,ha,mul_assoc]
  rw [h,B.term_inv hi]

theorem glue_restrict_aux (hn : 3 ≤ n) (ha : alt f) (hi : invariant f)
    (t : Fin n → G) (a : Fin n) (ht : ∀ i, i ≠ a → t i ∈ B.parts false) :
    B.glue f t = B.term f t := by
  let v : Centers B.parts := ↑(1:G)
  have he : (↑v.out : Centers B.parts) = ↑(1:G) := QuotientGroup.out_eq' v
  have hh := QuotientGroup.eq.mp he
  rw [mul_one] at hh
  have hh := (show ∀ x ∈ B.parts false, x ∈ e.range from fun x h => B.ran.symm ▸ h) _ hh
  obtain ⟨b,hb⟩ := hh
  obtain ⟨i,j,h₁,h₂,hij⟩ : ∃ i j : Fin n, i ≠ a ∧ j ≠ a ∧ i ≠ j := by
    let x : Fin n := ⟨0,by omega⟩
    let y : Fin n := ⟨1,by omega⟩
    let z : Fin n := ⟨2,by omega⟩
    by_cases h : x=a
    · exact ⟨y,z,by rw [←h];simp [y,x],by rw [←h];simp [z,x],by simp [y,z]⟩
    by_cases k : y=a
    · exact ⟨x,z,h,by rw [←k];simp [y,z],by simp [x,z]⟩
    exact ⟨x,y,h,k,by simp [x,y]⟩
  unfold glue
  rw [finsum_eq_single _ v]
  · have h : frame v t = fun k => e b*t k := by rw [hb];rfl
    rw [h,B.term_inv hi]
  · intro p hp
    exact by_contra (fun he => blocked B.free hp hij (ht i h₁) (ht j h₂) (B.term_sep ha he))

theorem glue_restrict (hn : 3 ≤ n) (ha : alt f) (hi : invariant f)
    (t : Fin n → E) : B.glue f (e ∘ t) = f t := by
  rw [B.glue_restrict_aux hn ha hi (e ∘ t) ⟨0,by omega⟩ (fun _ _ => B.mem _),B.term_restrict]

theorem glue_vanishes (hn : 3 ≤ n) (ha : alt f) (hi : invariant f)
    {M : Subgroup E} (hv : vanishes M f) : vanishes (M.map e) (B.glue f) := by
  intro t ht
  choose u hu he using ht
  rw [← show e ∘ u = t from funext he,B.glue_restrict hn ha hi]
  exact hv _ hu

theorem glue_marked (hn : 3 ≤ n) (ha : alt f) (hi : invariant f)
    {M : Subgroup E} (hv : marked M f) : marked (M.map e) (B.glue f) := by
  intro t a ht
  rw [B.glue_restrict_aux hn ha hi _ a (fun i hi => by
    obtain ⟨x,_,hx⟩ := ht i hi
    rw [←hx]
    exact B.mem _)]
  by_contra he
  obtain ⟨u,hu,hu'⟩ := average_witness he
  apply hu'
  apply hv _ a
  intro i hi
  obtain ⟨x,hx,h⟩ := ht i hi
  have hh : u i ∈ B.pick (t i) := hu i
  rw [← h,B.pick_eq,mem_singleton] at hh
  rwa [hh]

theorem glue_bound (hn : 3 ≤ n) (ha : alt f) (hi : invariant f) (hv : marked A f)
    {D : ℝ} (hd : 0 ≤ D) (hb : ∀ t, |f t| ≤ D) (t) : |B.glue f t| ≤ D := by
  by_cases h : ∃ p : Centers B.parts, B.term f (frame p t) ≠ 0
  · obtain ⟨p,hp⟩ := h
    unfold glue
    rw [finsum_eq_single _ p]
    · exact average_bound (fun _ => B.pick_ne _) hb
    · exact fun q hq => by_contra (fun h => hq
        (unique_center B.free hn (B.term_sep ha h) (B.term_strong ha hi hv hp)))
  push Not at h
  rw [glue,finsum_eq_zero_of_forall_eq_zero h,abs_zero]
  exact hd

theorem glue_weak_bound (hn : 3 ≤ n) (ha : alt f) (hi : invariant f) (hv : vanishes A f)
    {D : ℝ} (hd : 0 ≤ D) (hb : ∀ t, |f t| ≤ D) (t) :
    |B.glue f t| ≤ (n+1 : ℝ)*D := by
  obtain ⟨s,hs,h⟩ := centers_cover B.free hn t
  unfold glue
  rw [finsum_eq_sum_of_support_subset _ (s:=s)
    (fun p hp => h p (B.term_visible ha hi hv hp))]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g:=fun _ => D) (fun _ _ => average_bound (fun _ => B.pick_ne _) hb)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hd

end
end ZeroSeminorm.Diagonal.Amalgam.Bond
