module

public import Proofs.Single.Nielsen

public import Proofs.Single.Perturb

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Label
open Power Grid
variable {X P Q : Type} [Group P] [Group Q]
variable {p : ℕ} [hp : Fact p.Prime] [Finite Q] (e : FreeGroup Bool →* P) (π : P →* Q)

omit hp in
lemma full {G : Type} [Group G] (hg : IsPGroup p G)
    (t : FreeGroup Bool →* G) (ht : Function.Surjective t)
    (m : ℕ) (hm : Nat.Coprime m p) (z : FreeGroup Bool →* G)
    (hz : ∀ b, z (of b) = t (of b)^m) : Function.Surjective z := by
  have he (x : FreeGroup Bool) : t x ∈ z.range := by
    induction x using FreeGroup.induction_on with
    | one => rw [map_one]; exact z.range.one_mem
    | of b =>
      obtain ⟨k,hk⟩ := hg (t (of b))
      exact Grid.power hk (hm.pow_right k) ⟨of b,hz b⟩
    | inv_of b hb => rw [map_inv]; exact z.range.inv_mem hb
    | mul x y hx hy => rw [map_mul]; exact z.range.mul_mem hx hy
  intro g
  obtain ⟨x,rfl⟩ := ht g
  exact he x

lemma generators : ∃ s : Finset (FreeGroup Bool),
    Subgroup.closure (s : Set _) = (π.comp e).ker := by
  let H := (π.comp e).ker
  have : H.FiniteIndex := by infer_instance
  obtain ⟨s,hs,hf⟩ := H.fg_iff.mp ((Group.fg_iff_subgroup_fg H).mp (by infer_instance))
  exact ⟨hf.toFinset,by rw [hf.coe_toFinset,hs]⟩

lemma build [Fintype X] (p : ℕ) [hp : Fact p.Prime] (he : Function.Injective e)
    (f : X → FreeGroup Bool) :
    ∃ (χ : V X →* P) (τ : FreeGroup Bool →* P),
      Function.Injective χ ∧ π.comp τ = π.comp e ∧
      (∀ x, ∃ y ∈ π.ker, χ (of (.inr x)) = τ (f x) * y^p) ∧
      (∀ b, χ (of (.inl b)) = τ (of b)) ∧
      ∀ (G : Type) [Group G], IsPGroup p G → ∀ t : P →* G,
        Function.Surjective (t.comp e) → Function.Surjective (t.comp τ) := by
  let k := Nat.card Q * (Fintype.card X + 1)
  let m := p*k+1
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  have hk : Fintype.card X < m := by
    have hu : Fintype.card X + 1 ≤ k := Nat.le_mul_of_pos_left _ Nat.card_pos
    have hv := Nat.le_mul_of_pos_left k hp.out.pos
    unfold m; omega
  obtain ⟨j,hj⟩ := large hk
  let l := Nat.card Q * p
  have : NeZero l := ⟨(Nat.mul_pos Nat.card_pos hp.out.pos).ne'⟩
  let a := e.comp (draw j)
  let τ := a.comp β
  let χ := (a.comp (power l)).comp (lift f)
  have st : (power l).comp β = (β : FreeGroup Bool →* V X) := by
    ext b : 1; simp [power,β]
  have hv (b : Bool) : τ (of b) = e (of b)^m := by
    change e (draw j (β (of b))) = _
    rw [β,FreeGroup.map.of,draw_bool,map_pow]
  refine ⟨χ,τ,he.comp ((draw_inj j hj).comp (power_inj.comp (adjust f))),?_,?_,?_,?_⟩
  · ext b : 1
    rw [MonoidHom.comp_apply,hv,map_pow,MonoidHom.comp_apply,pow_succ]
    have hd : Nat.card Q ∣ p*k := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard (π (e (of b)))).trans hd),one_mul]
  · intro x
    refine ⟨a (of (.inr x))^(Nat.card Q),by rw [MonoidHom.mem_ker,map_pow,pow_card_eq_one'],?_⟩
    change a (power l (lift f (of (.inr x)))) = _
    rw [lift,FreeGroup.lift_apply_of,Sum.elim_inr,map_mul,← MonoidHom.comp_apply,st]
    simp [power,τ,l,pow_mul]
  · intro b
    change a (power l (lift f (of (.inl b)))) = _
    simp [lift,power,τ,β]
  intro G _ hg t ht
  have hm : Nat.Coprime m p := (Nat.coprime_mul_left_add_left 1 p k).mpr (Nat.coprime_one_left p)
  exact full hg _ ht m hm _ (fun b => by rw [MonoidHom.comp_apply,hv,map_pow]; rfl)

end Label
end PadicBetti.Single
