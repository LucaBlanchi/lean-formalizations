module

public import Proofs.Substitution

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter Monoid FreeBase SemidirectProduct ProfiniteFibres.Dilation

variable {Y K : Type} [Group K]
variable (δ : Torus →* MulAut K)

abbrev P (Y : Type) (δ : Torus →* MulAut K) := Total (Big Y) δ

def substP (Y : Type) (δ : Torus →* MulAut K) (n : ℕ) : P Y δ →* P Y δ :=
  SemidirectProduct.map (substJ Y K n) (MonoidHom.id _) (by
    intro u
    apply Coprod.hom_ext
    · apply Coprod.hom_ext <;> apply MonoidHom.ext <;> intro x
      · obtain ⟨y,hy⟩ := subst_left (K:=K) n x
        change substJ _ _ _ (Coprod.inl (Coprod.inl x)) = Coprod.inl (Coprod.inl y) at hy
        simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MonoidHom.id_apply,on_left,hy]
      simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MonoidHom.id_apply,on_left,subst_right]
    apply MonoidHom.ext
    intro x
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MonoidHom.id_apply,on_right,subst_k])

lemma separates_P [Nonempty Y] : separates (substP Y δ) := by
  rintro ⟨w,t⟩ h
  by_cases hw : w = 1
  · exact Eventually.of_forall fun _ he => h (SemidirectProduct.ext hw (congrArg (fun x : P Y δ => x.right) he : t = 1))
  filter_upwards [subst_separates w hw] with n hn he
  exact hn (congrArg SemidirectProduct.left he)

def remember (Y : Type) : FreeGroup (Big Y) →* FreeGroup Y :=
  FreeGroup.lift (Sum.elim (Sum.elim FreeGroup.of (fun _ => 1)) (fun _ => 1))

def shiftWord (Y : Type) (n : ℕ) : FreeGroup Y →* FreeGroup (Big Y) :=
  FreeGroup.lift (fun y => (anchor Y ^ n) * aLetter y * (anchor Y ^ n)⁻¹ * (bLetter y)⁻¹)

lemma remembered (n : ℕ) (w : FreeGroup Y) : remember Y (shiftWord Y n w) = w := by
  suffices he : (remember Y).comp (shiftWord Y n) = MonoidHom.id _ by exact DFunLike.congr_fun he w
  apply FreeGroup.ext_hom; intro y
  simp [remember,shiftWord,anchor,aLetter,bLetter,firstLetter,extra]

def root (Y : Type) (δ : Torus →* MulAut K) : FreeGroup (Big Y) →* P Y δ :=
  SemidirectProduct.inl.comp (vertex Y K)

variable {D : Type} [Group D] {m n : ℕ} (p : P Y δ →* D)

lemma invisible_word
    (he : p (root Y δ (anchor Y)) ^ m = p (root Y δ (anchor Y)) ^ n) (w : FreeGroup Y) :
    p (substP Y δ n (root Y δ (shiftWord Y m w))) = 1 := by
  suffices h : (((p.comp (substP Y δ n)).comp (root Y δ)).comp (shiftWord Y m)) = 1 from
    DFunLike.congr_fun h w
  let f := p.comp (SemidirectProduct.inl (φ:=on_K (Big Y) δ))
  change f (vertex Y K (anchor Y)) ^ m = f (vertex Y K (anchor Y)) ^ n at he
  apply FreeGroup.ext_hom; intro y
  change f (substJ _ _ n (vertex _ _ (shiftWord Y m (FreeGroup.of y)))) = 1
  rw [shiftWord,FreeGroup.lift_apply_of]
  simp only [map_mul,map_inv,map_pow,subst_anchor,subst_a,subst_b,he,mul_inv_cancel]

lemma untwisted {v : FreeGroup (Big Y)} (h : p (root Y δ v) = 1) (g : P Y δ) :
    p (full_twist _ δ v g) = p g := by
  let f := p.comp SemidirectProduct.inl
  have he (x : J Y K) : f (across_twist _ K v x) = f x := by
    induction x using Coprod.induction_on with
    | mul x y hx hy => rw [map_mul,map_mul,hx,hy,map_mul]
    | inr x => simp [across_twist]
    | inl x =>
      induction x using Coprod.induction_on with
      | mul x y hx hy => rw [map_mul,map_mul,map_mul,hx,hy,map_mul]
      | inl x => simp [across_twist]
      | inr x =>
        change f (Coprod.inl (Coprod.inl v)) = 1 at h
        simp [across_twist,h]
  rw [← inl_left_mul_inr_right g,map_mul,map_mul,map_mul]
  exact congrArg (· * p (SemidirectProduct.inr g.right)) (he g.left)

lemma eventual_twist {v : ℕ → FreeGroup Y} {k : ℕ → ℕ} (h : ∀ᶠ i in atTop,
    p (root Y δ (anchor Y)) ^ k i = p (root Y δ (anchor Y)) ^ n) :
    ∀ᶠ i in atTop, ∀ g, p (substP Y δ n
      (full_twist _ δ (shiftWord Y (k i) (v i)) g)) = p (substP Y δ n g) := by
  filter_upwards [h] with i hi g
  exact untwisted δ (p.comp (substP Y δ n)) (invisible_word δ p hi (v i)) g

end ProfiniteFibres.Tower
