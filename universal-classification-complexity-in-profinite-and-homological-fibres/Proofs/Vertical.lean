module

public import Proofs.OrbitChoice

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M : Type} [Group G] [Group D] [AddCommGroup M]
  {p : G →* D} {F H : Mix D G M} {n : ℕ}

variable {f g : Raw G M}

def VCycle (p : G →* D) (n : ℕ) (f : Raw G M) := Pure (n+1) f ∧ KFixed p f ∧ d f = 0

def retract (p : G →* D) (hp : Function.Surjective p) (x : G) : p.ker :=
  ⟨x * (hp (p x)).choose⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,
    (hp (p x)).choose_spec,mul_inv_cancel]⟩
lemma retract_mul (hp : Function.Surjective p) (a : p.ker) (x : G) :
    retract p hp (a.val*x) = a * retract p hp x := by
  apply Subtype.ext
  change a.val*x*(hp (p (a.val*x))).choose⁻¹ = a.val*(x*(hp (p x)).choose⁻¹)
  rw [map_mul,show p a = 1 from a.property,one_mul,mul_assoc]
lemma KFixed.pull (hp : Function.Surjective p) {u : Raw p.ker M} (h : Invariant u) :
    KFixed p (res (retract p hp) u) := by
  intro a
  rw [res_res,show retract p hp ∘ (a.val * ·) = (a * ·) ∘ retract p hp from
    funext (retract_mul hp a),← res_res,h.eq]

lemma VCycle.back (h : VCycle p n f) : Cycle n (res p.ker.subtype f) :=
  ⟨h.1.res _,h.2.1.back,show d _ = 0 by rw [← res_d,h.2.2,map_zero]⟩
lemma VCycle.pull (hp : Function.Surjective p) {u : Raw p.ker M} (h : Cycle n u) :
    VCycle p n (res (retract p hp) u) :=
  ⟨h.1.res _,KFixed.pull hp h.2.1,by rw [← res_d,h.eq,map_zero]⟩
lemma VCycle.sub (h : VCycle p n f) (k : VCycle p n g) : VCycle p n (f-g) :=
  ⟨h.1.sub k.1,h.2.1.sub k.2.1,by rw [map_sub,h.2.2,k.2.2,sub_zero]⟩
lemma VCycle.smul (h : VCycle p n f) (m : ℕ) : VCycle p n (m • f) :=
  ⟨h.1.smul m,h.2.1.smul m,by rw [map_nsmul,h.2.2,smul_zero]⟩
lemma VCycle.slide (h : VCycle p n f) (hp : Function.Surjective p) :
    ∃ b, KFixed p b ∧ d b = f - res (retract p hp) (res p.ker.subtype f) := by
  let r := p.ker.subtype ∘ retract p hp
  refine ⟨K r id f,?_,?_⟩
  · intro a
    have e := congrArg (K r id) (h.2.1 a)
    rw [k_res] at e
    rw [res_k,show r ∘ (a.val * ·) = (a.val * ·) ∘ r from
      funext fun x => congrArg p.ker.subtype (retract_mul hp a x)]
    exact e
  have e := prism r id f
  rw [h.2.2,map_zero,add_zero,res_id] at e
  rw [res_res]
  exact e
lemma VCycle.exact (h : VCycle p n f) (hp : Function.Surjective p)
    (hu : Exact n (res p.ker.subtype f)) : ∃ b, KFixed p b ∧ d b = f := by
  obtain ⟨u,_,hi,_,he⟩ := hu
  obtain ⟨b,hb,hb'⟩ := h.slide hp
  refine ⟨b + res (retract p hp) u,?_,?_⟩
  · intro a; rw [map_add,hb a,KFixed.pull hp hi a]
  rw [map_add,hb',← res_d,show d u = _ from he,sub_add_cancel]

lemma VCycle.exact_zero (h : VCycle p 0 f) : ∃ b, KFixed p b ∧ d b = f := by
  refine ⟨head 1 f,?_,?_⟩
  · intro a
    funext l; cases l with
    | nil => rfl
    | cons x l =>
      have he := h.1.took 1
      rw [he.res _ _ (by simp),he _ (by simp)]
  have he := congrArg (head 1) h.2.2
  rw [head_d,head_zero,sub_eq_zero] at he
  exact he.symm

end ProfiniteFibres.Ordinary
