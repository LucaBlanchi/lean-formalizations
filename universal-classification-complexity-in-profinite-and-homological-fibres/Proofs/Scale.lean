module

public import Proofs.LocalizedLift

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

abbrev Torus := Z × Z

def first : Torus := (.ofAdd 1,1)
def second : Torus := (1,.ofAdd 1)

def Scales {A : Type} [CommGroup A] (d : Torus →* MulAut A) :=
  (∀ a, d first a = a ^ 2) ∧ (∀ a, d second a = a ^ odd)

lemma factors (t : Torus) : t = first ^ t.1.toAdd * second ^ t.2.toAdd := by
  ext <;> simp [first,second]

lemma generates : Subgroup.closure ({first,second} : Set Torus) = ⊤ := by
  apply top_unique
  intro t _
  rw [factors t]
  apply Subgroup.mul_mem <;> apply Subgroup.zpow_mem <;> apply Subgroup.subset_closure <;> simp

lemma scale_central {s : MulAut A} {m : ℕ} (h : ∀ a, s a = a ^ m)
    (u : MulAut A) : Commute s u := by
  apply MulEquiv.ext
  intro a
  rw [MulAut.mul_apply,MulAut.mul_apply,h,h,map_pow]

variable {d : Torus →* MulAut A}

lemma central (hd : Scales d) (t : Torus) (u : MulAut A) : Commute (d t) u := by
  rw [factors t,map_mul,map_zpow,map_zpow]
  exact ((scale_central hd.1 u).zpow_left _).mul_left ((scale_central hd.2 u).zpow_left _)

lemma both (hd : Scales d) (a : A) : d (first * second) a = a ^ q := by
  rw [mul_comm first second,map_mul,MulAut.mul_apply,hd.2,hd.1,← pow_mul]

variable [IsMulTorsionFree A]

include h in
lemma scales : ∃ d : Torus →* MulAut A, Scales d := by
  obtain ⟨s,hs⟩ := power_aut h (d:=2) (by decide)
  obtain ⟨r,hr⟩ := power_aut h (d:=odd) (by decide)
  let d : Torus →* MulAut A := {
    toFun := fun t => s ^ t.1.toAdd * r ^ t.2.toAdd
    map_one' := by simp
    map_mul' := by
      intro t u
      simp [zpow_add,mul_assoc]
      rw [← mul_assoc (s ^ u.1.toAdd),((scale_central hs _).zpow_left _).eq,mul_assoc] }
  refine ⟨d,?_,?_⟩
  · intro a
    change (s ^ (1:ℤ) * r ^ (0:ℤ)) a = a ^ 2
    simpa using hs a
  · intro a
    change (s ^ (0:ℤ) * r ^ (1:ℤ)) a = a ^ odd
    simpa using hr a

include h in
lemma extend_aut :
    ∃ r : MulAut RankFour →* MulAut A, ∀ u x, r u (j x) = j (u x) := by
  obtain ⟨t,ht⟩ := power_aut h (dvd_refl q)
  have ex (u : MulAut RankFour) : ∃ f : A →* A, ∀ x, f (j x) = j (u x) := by
    obtain ⟨f,hf⟩ := lift h (j.comp u.toMonoidHom) t (by intro x; rw [ht,map_pow])
    exact ⟨f,Extends.on_base _ _ hf⟩
  choose f hf using ex
  have inv (u : MulAut RankFour) : (f u⁻¹).comp (f u) = MonoidHom.id _ :=
    unique h (fun x => by simp [hf])
  let r (u : MulAut RankFour) :=
    MonoidHom.toMulEquiv (f u) (f u⁻¹) (inv u) (by simpa using inv u⁻¹)
  have hr (u : MulAut RankFour) (x) : r u (j x) = j (u x) := hf _ _
  refine ⟨{ toFun := r, map_one' := ?_, map_mul' := ?_ },hr⟩
  · exact MulEquiv.ext (fun a => DFunLike.congr_fun
      (unique h (f:=(r 1).toMonoidHom) (g:=MonoidHom.id A) (by intro x; simp [hr])) a)
  intro u v
  exact MulEquiv.ext (fun a => DFunLike.congr_fun
    (unique h (f:=(r (u*v)).toMonoidHom) (g:=(r u * r v).toMonoidHom) (by intro x; simp [hr])) a)

end ProfiniteFibres.Dilation
