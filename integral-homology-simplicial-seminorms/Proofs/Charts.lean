module

public import Proofs.LocalModel
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace ZeroSeminorm.Digits

open Filter SemidirectProduct Multiplicative
noncomputable section

def wrap {d : ℕ} (h : 0 < d) (x : ℤ) : Fin d :=
  ⟨(x%d).toNat, by
    have := Int.emod_lt_of_pos x (show (0:ℤ) < d by omega)
    omega⟩

theorem wrap_eq {d : ℕ} (h : 0 < d) (x : ℤ) : ((wrap h x).val:ℤ) = x%d :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem wrap_mod {d : ℕ} (h : 0 < d) (x : ℤ) : ((wrap h x).val:ℤ) ≡ x [ZMOD d] := by
  rw [wrap_eq,Int.ModEq,Int.emod_emod]

theorem wrap_self {d : ℕ} (h : 0 < d) (i : Fin d) : wrap h i.val = i :=
  Fin.ext (by have := wrap_eq h i.val; rw [Int.emod_eq_of_lt (by omega) (by omega)] at this;omega)

theorem wrap_sub {d : ℕ} (h : 0 < d) (s : ℤ) (i : Fin d) :
    wrap h ((wrap h (i.val-s)).val - -s) = i := by
  have he := (wrap_mod h (i.val-s)).sub (Int.ModEq.refl (-s))
  rw [sub_neg_eq_add,sub_neg_eq_add,sub_add_cancel] at he
  apply Fin.ext
  have he' : ((wrap h (i.val-s)).val - -s : ℤ)%d = i.val := by
    rw [sub_neg_eq_add]
    exact Eq.trans he (Int.emod_eq_of_lt (by omega) (by omega))
  exact (congrArg Int.toNat he').trans (Int.toNat_natCast _)

def rotate {d : ℕ} (h : 0 < d) (s : ℤ) : Equiv.Perm (Fin d) where
  toFun i := wrap h (i.val-s)
  invFun i := wrap h (i.val- -s)
  left_inv := wrap_sub h s
  right_inv i := by simpa only [neg_neg] using wrap_sub h (-s) i

variable {E K : Type} [Group E] [Group K] {j : E →* K} {b : ℕ}

/-- An eventually correct family of finite, equivariant retractions.
Equivariance and the diagonal identity need hold only for fixed inputs. -/
structure Charts (j : E →* K) (b : ℕ) where
  pos : 0 < b
  coord : ∀ m : ℕ, Fin (b^m) → K → E
  twist : ∀ m : ℕ, K → Equiv.Perm (Fin (b^m))
  shift : ∀ a x : K, ∀ᶠ m in atTop, ∀ l,
    coord m l (a*x) = coord m l a * coord m (twist m a l) x
  diag : ∀ x : E, ∀ᶠ m in atTop, ∀ l, coord m l (j x) = x

  weight : K →* Multiplicative ℤ
  supported : ∀ x : E, weight (j x) = 1
  trivial : ∀ m x, weight x = 1 → twist m x = 1

theorem charts_of_shadow (hb : 0 < b) (φ : K →* Wreath E)
    (hj : ∀ x, φ (j x) = diagonal E x)
    (hφ : ∀ x, ∃ X, Shadow b (φ x) X) : Nonempty (Charts j b) := by
  choose p hp using hφ
  refine ⟨⟨hb,fun m l x => (p x m).left l.val,
    fun m a => rotate (pow_pos hb m) (p a m).right.toAdd,?_,?_,rightHom.comp φ,?_,?_⟩⟩
  · intro a x
    have h : Shadow b (φ (a*x)) (fun m => p a m * p x m) := by
      rw [map_mul]
      exact (hp a).mul (hp x)
    filter_upwards [(hp _).unique h] with m he
    intro l
    rw [he]
    change _ * (p x m).left (l.val-(p a m).right.toAdd) = _
    apply congrArg ((p a m).left l.val * ·)
    symm
    apply (hp x).periodic
    convert wrap_mod (pow_pos hb m) ((l.val:ℤ)-(p a m).right.toAdd) using 1 <;> rfl
  · intro x
    have h : Shadow b (φ (j x)) (fun _ => diagonal E x) := by
      rw [hj]
      exact ⟨fun _ => rfl,fun _ _ _ _ => rfl,fun _ => Eventually.of_forall fun _ _ => rfl⟩
    filter_upwards [(hp _).unique h] with m he
    intro l
    rw [he]
    rfl

  · intro x
    rw [MonoidHom.comp_apply,hj]
    rfl
  · intro m x h
    change (φ x).right = 1 at h
    rw [(hp x).fixed,h]
    ext i
    change (wrap (pow_pos hb m) (i.val-(0:ℤ))).val = i.val
    rw [sub_zero,wrap_self]

theorem generator_map (z t : ℕ → E) :
    ∃ π : FTwo →* joint z t, Function.Surjective π := by
  let f : Bool → Wreath (Bool → E) :=
    fun i => if i then inr (ofAdd 1) else inl (symbol z t)
  let π := FreeGroup.lift f
  have h : joint z t = π.range := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro g (hg|hg)
      · exact MonoidHom.mem_range.mpr ⟨FreeGroup.of true, FreeGroup.lift_apply_of.trans hg.symm⟩
      · exact MonoidHom.mem_range.mpr ⟨FreeGroup.of false, FreeGroup.lift_apply_of.trans
          (show _ = g from (Set.mem_singleton_iff.mp hg).symm)⟩
    · have h' : ∀ x, π x ∈ joint z t := by
        intro x
        induction x using FreeGroup.induction_on with
        | one => exact (map_one π).symm ▸ (joint z t).one_mem
        | of i =>
          rw [show π (FreeGroup.of i) = f i from FreeGroup.lift_apply_of]
          cases i
          · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
          · exact Subgroup.subset_closure (Set.mem_insert _ _)
        | inv_of i =>
          rw [map_inv,show π (FreeGroup.of i) = f i from FreeGroup.lift_apply_of]
          apply (joint z t).inv_mem
          cases i
          · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
          · exact Subgroup.subset_closure (Set.mem_insert _ _)
        | mul _ _ h₁ h₂ =>
          rw [map_mul]
          exact (joint z t).mul_mem h₁ h₂
      rintro _ ⟨x,rfl⟩
      exact h' _
  rw [h]
  exact ⟨π.rangeRestrict,π.rangeRestrict_surjective⟩

theorem duplex (E : Type) [Group E] [Countable E] (h : commutator E = ⊤) :
    ∃ K : Type, ∃ _ : Group K, (∃ π : FTwo →* K, Function.Surjective π) ∧
    ∃ j : E →* K, Function.Injective j ∧ Nonempty (Charts j 11) ∧ Nonempty (Charts j 13) := by
  obtain ⟨p,hp⟩ := exists_surjective_nat (E × E)
  let z := Prod.fst ∘ p
  let t := Prod.snd ∘ p
  let j := (both E).codRestrict (joint z t) (contains hp h)
  refine ⟨joint z t,inferInstance,generator_map z t,j,?_,?_⟩
  · intro a b he
    exact congrArg (fun x : joint z t => (x.val.left 0) false) he
  have both' (i : Bool) : Nonempty (Charts j (radix i)) :=
    charts_of_shadow (by cases i <;> decide) ((channel i).comp (joint z t).subtype)
      (fun _ => rfl) (fun x => model_exists (radix_ok i) z t (channel_mem i x))
  exact ⟨both' false,both' true⟩

end
end ZeroSeminorm.Digits
