module

public import Proofs.SquareDifferential

@[expose] public section

namespace ProductVolume.Singular

open Chain
noncomputable section

variable {K : Family} {n : ℕ}

def bounded (f : Co K n) : Prop := ∃ c : ℝ, 0 ≤ c ∧ BoundedBy f c
def sameClass (f g : Co K (n+1)) : Prop :=
  ∃ h : Co K n, bounded h ∧ ∀ x, f x - g x = h (bd K n x)
def bounds (f : Co K (n+1)) : Set ℝ :=
  {c | 0 ≤ c ∧ ∃ g, sameClass g f ∧ BoundedBy g c}
def classNorm (f : Co K (n+1)) := sInf (bounds f)

variable {f g h : Co K (n+1)} {u v : ℝ}

theorem bounded.add {s t : Co K n} (a : bounded s) (b : bounded t) : bounded (s+t) := by
  obtain ⟨u,hu,hs⟩ := a
  obtain ⟨v,hv,ht⟩ := b
  exact ⟨u+v,add_nonneg hu hv,fun x => (abs_add_le _ _).trans (add_le_add (hs x) (ht x))⟩

theorem sameClass.refl (f : Co K (n+1)) : sameClass f f :=
  ⟨0,⟨0,le_rfl,fun _ => by simp⟩,fun _ => by simp⟩

theorem sameClass.symm (e : sameClass f g) : sameClass g f := by
  obtain ⟨a,⟨c,hc,ha⟩,he⟩ := e
  exact ⟨-a,⟨c,hc,fun x => by simpa using ha x⟩,fun x => by rw [← neg_sub,he]; rfl⟩

theorem sameClass.trans (e : sameClass f g) (e' : sameClass g h) : sameClass f h := by
  obtain ⟨a,ha,he⟩ := e
  obtain ⟨b,hb,hb'⟩ := e'
  refine ⟨a+b,ha.add hb,fun x => ?_⟩
  rw [LinearMap.add_apply,← he,← hb'];ring

theorem sameClass.closed (e : sameClass f g) (hg : Closed g) : Closed f := by
  obtain ⟨a,_,he⟩ := e
  intro x
  simpa only [hg x,bd_bd,map_zero,sub_zero] using he (bd K _ x)

theorem alternating_bounded {s : Co K n} (a : bounded s) : bounded (alternating s) := by
  obtain ⟨u,hu,h⟩ := a
  refine ⟨u,hu,fun x => ?_⟩
  rw [alternating,LinearMap.comp_apply,← Real.norm_eq_abs]
  exact (bound (f:=s) (K:=u) (fun y => by rw [Real.norm_eq_abs]; exact h y) _).trans
    (mul_le_of_le_one_right hu (alt_norm _))

theorem sameClass.alt (hf : Closed f) (b : bounded f) : sameClass (alternating f) f := by
  obtain ⟨c,hc,h⟩ := b
  refine ⟨f.comp (H K n),⟨c * ‖prism n‖,by positivity,?_⟩,?_⟩
  · intro x
    rw [LinearMap.comp_apply,H,natural_basis,← Real.norm_eq_abs]
    exact bound (f:=f.comp (push x (n+1))) (fun w => by
      rw [LinearMap.comp_apply,push_basis,Real.norm_eq_abs];exact h _) _
  · intro x
    have H' := hf (H K (n+1) x)
    rw [homotopy,map_sub,map_sub,sub_eq_zero] at H'
    exact H'

theorem bounded_internal {p q : ℕ} {a : Co K (p+1)} {b : Co K (q+1)}
    (ha : bounded a) (hb : bounded b) : bounded (internal a b) := by
  obtain ⟨u,hu,a'⟩ := ha
  obtain ⟨v,hv,b'⟩ := hb
  exact ⟨_,mul_nonneg hu hv,internal_norm a' b'⟩

theorem sameClass.square {a b : Co K 3} (e : sameClass a b) (ha : Closed a) (hb : Closed b)
    (Ba : bounded a) (Bb : bounded b) : sameClass (internal a a) (internal b b) := by
  obtain ⟨p,hp,H⟩ := e
  refine ⟨internal p a + internal b p,(bounded_internal hp Ba).add (bounded_internal Bb hp),?_⟩
  have E : internal a a - internal b b = (internal p a + internal b p).comp (bd K 4) := by
    apply lin_ext;intro z
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.add_apply,internal_basis,
        internal_basis,internal_d,internal_d,ha,hb,← H,← H]
    have h₀ : bigRight 1 2 ∘ (0:Fin 4).succAbove = back 2 2 := by funext i; fin_cases i <;> rfl
    have h₁ : bigLeft 2 1 ∘ (Fin.last 3).succAbove = front 2 2 := by funext i; fin_cases i <;> rfl
    rw [h₀,h₁,show bigLeft 1 2 = front 2 2 by rfl,show bigRight 2 1 = back 2 2 by rfl]
    ring
  exact fun x => DFunLike.congr_fun E x

end
end ProductVolume.Singular
