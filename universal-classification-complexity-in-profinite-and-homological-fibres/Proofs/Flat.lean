module

public import Proofs.Prism
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical
variable {G D : Type} [Group G] {N : Subgroup G} (M : Mean N)
variable {f g : C G} {n : ℕ} {a b : ℝ}

lemma pull_smooth (x : G) (f : C G) :
    pull (x*·) (smooth M f) = smooth M (pull (x*·) f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons z l ih =>
    change smooth M f ((x*z)::l.map (x*·)) = _
    rw [smooth,smooth]
    congr 1
    funext y
    rw [mul_assoc]
    exact ih _

lemma pull_prism (x : G) (f : C G) :
    pull (x*·) (prism M f) = prism M (pull (x*·) f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons z l ih =>
    change prism M f ((x*z)::l.map (x*·)) = _
    rw [prism,prism]
    exact congrArg₂ (·-·) (congrFun (pull_smooth M x (tailAt f (x*z))) (z::l)) (ih _)

variable [Group D] {p : G →* D} (μ : Mean p.ker)

lemma smooth_pull (f : C D) : smooth μ (pull p f) = pull p f := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [smooth]
    refine Eq.trans ?_ (μ.const (pull p f (x::l)))
    congr 1
    funext y
    have e : tailAt (pull p f) (x*y.val) = pull p (tailAt f (p x)) := by
      funext k; simp [tailAt,pull,MonoidHom.mem_ker.mp y.property]
    rw [e,ih]
    rfl

lemma smooth_flat (hf : Good f) {l k : List G} (he : l.map p = k.map p) :
    smooth μ f l = smooth μ f k := by
  induction l generalizing f k with
  | nil => simp at he; subst k; rfl
  | cons x l ih =>
    cases k with
    | nil => simp at he
    | cons z k =>
      simp only [List.map_cons,List.cons.injEq] at he
      let a : p.ker := ⟨z⁻¹*x,by rw [MonoidHom.mem_ker,map_mul,map_inv,he.1,inv_mul_cancel]⟩
      have ha (y : p.ker) : z * (a*y).val = x * y.val := by simp [a,← mul_assoc]
      obtain ⟨C,hC⟩ := hf (k.length+1)
      rw [smooth,smooth]
      refine Eq.trans ?_ (μ.left a (fun y => smooth μ (tailAt f (z*y.val)) k)
        C (fun y => (hC.head _).smooth μ k rfl))
      congr 1
      funext y
      rw [ha]
      exact ih (hf.head _) he.2

end ProfiniteFibres.Bounded
