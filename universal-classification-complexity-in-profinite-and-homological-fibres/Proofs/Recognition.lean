module

public import Proofs.Match

@[expose] public noncomputable section

namespace ProfiniteFibres.Input

open Monoid

variable {B R Q W : Type} [Group B] [Group R] [Group Q] [Group W] (I : Input B R Q)

/-- Restricting the two tests to any finite-index subgroup of the
free product still detects the full parameter, even up to inner twists. -/
lemma detects {s t : Q} {K : Subgroup (Double R)} [K.FiniteIndex] (z : Q)
    (h : ∀ x ∈ K, I.test t x = MulAut.conj z (I.test s x)) : s = t := by
  have hz : z = 1 := by
    apply I.centerless
    ext q
    obtain ⟨x,hx,rfl⟩ := I.dense (K.comap Coprod.inl) q
    simpa only [test_left,map_one,MulAut.one_apply] using (h _ hx).symm
  subst z
  apply I.centerless
  ext q
  obtain ⟨x,hx,rfl⟩ := I.dense (K.comap Coprod.inr) q
  simpa only [test_right,map_one,MulAut.one_apply] using (h _ hx).symm

lemma recognize {s t : Q} (p q p' q' : W →* Double R) [p.range.FiniteIndex]
    (hp : ∀ w, I.test 1 (q w) = I.test s (p w))
    (hp' : ∀ w, I.test 1 (q' w) = I.test t (p' w))
    (c d : Double R) (h : ∀ w, p' w = MulAut.conj c (p w))
    (k : ∀ w, q' w = MulAut.conj d (q w)) : s = t := by
  apply I.detects (K:=p.range) ((I.test t c)⁻¹ * I.test 1 d)
  rintro _ ⟨w,rfl⟩
  have e := hp' w
  rw [h,k] at e
  simp only [MulAut.conj_apply,map_mul,map_inv,hp] at e
  simp only [MulAut.conj_apply,mul_inv_rev,inv_inv]
  calc
    I.test t (p w) =
        (I.test t c)⁻¹ * (I.test t c * I.test t (p w) * (I.test t c)⁻¹) * I.test t c := by
          simp [mul_assoc]
    _ = _ := by rw [← e]; simp [mul_assoc]

lemma finite_image {G D : Type} [Group G] [Group D] (g : G →* D)
    (hg : Function.Surjective g) (f : W →* G) [f.range.FiniteIndex] :
    (g.comp f).range.FiniteIndex := by
  rw [MonoidHom.range_comp]
  exact Subgroup.FiniteIndex.map_of_surjective _ hg

/-- Two possible matchings of the coordinate representations. -/
def Matched (p q p' q' : W →* Double R) :=
  ∃ c d : Double R, (∀ w, p' w = MulAut.conj c (p w)) ∧ (∀ w, q' w = MulAut.conj d (q w))

theorem recognition (s t : R) (f g : W →* Double B)
    [f.range.FiniteIndex] (h :
      Matched (I.left.comp f) ((I.right s).comp f) (I.left.comp g) ((I.right t).comp g) ∨
      Matched ((I.right s).comp f) (I.left.comp f) (I.left.comp g) ((I.right t).comp g)) :
    I.π s = I.π t ∨ (I.π s)⁻¹ = I.π t := by
  rcases h with ⟨c,d,hc,hd⟩|⟨c,d,hc,hd⟩
  · have := finite_image I.left I.left_onto f
    exact .inl (I.recognize _ _ _ _ (fun x => I.relation s (f x))
      (fun x => I.relation t (g x)) c d hc hd)
  · have := finite_image (I.right s) (I.right_onto s) f
    exact .inr (I.recognize _ _ _ _ (fun x => I.reverse_relation s (f x))
      (fun x => I.relation t (g x)) c d hc hd)

end ProfiniteFibres.Input
