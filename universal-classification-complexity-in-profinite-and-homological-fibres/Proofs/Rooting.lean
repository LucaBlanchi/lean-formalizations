module

public import Proofs.Refine
public import Mathlib.Algebra.Group.Conj

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D E M : Type} [Group G] [Group D] [Group E] [AddCommGroup M]
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable {m : ℕ}

structure Rooting (p : G →* D) (q : G →* E) (u : E →* D) (m : ℕ)
    extends Refines p q u where
  r : q.ker →* p.ker
  root : ∀ x, r x ^ m = toRefines.ι x
  unique : Function.Injective (fun a : p.ker => a^m)

namespace Rooting
variable (h : Rooting p q u m)

def s (x : E) := (h.onto x).choose
lemma qs (x : E) : q (h.s x) = x := (h.onto x).choose_spec
def lift (x : E) (a : G) : G := h.s x * (h.r (retract q h.onto ((h.s x)⁻¹*a))).val

lemma slide (x : E) (a : G) : ∃ c : p.ker, ∀ b,
    h.lift (q a*x) (a*b) = c.val * (a * h.lift x b) := by
  let t := h.s (q a*x)
  have ht : q t = q a * x := h.qs _
  let k : q.ker := ⟨t⁻¹ * a * h.s x,by simp [MonoidHom.mem_ker,ht,h.qs,mul_assoc]⟩
  let c : p.ker := ⟨t * (h.r k).val * (a*h.s x)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,show p (h.r k) = 1 from (h.r k).property,mul_one,
      map_inv,← h.agree,← h.agree (a*h.s x),ht,map_mul q,h.qs,mul_inv_cancel]⟩
  refine ⟨c,?_⟩
  intro b
  change t * (h.r (retract q h.onto (t⁻¹*(a*b)))).val =
    t * (h.r k).val * (a*h.s x)⁻¹ * (a * (h.s x * _))
  have e : t⁻¹*(a*b) = k.val*((h.s x)⁻¹*b) := by
    change _ = t⁻¹*a*h.s x*((h.s x)⁻¹*b); group
  rw [e,retract_mul,map_mul,Subgroup.coe_mul]; group

lemma at_kernel (x : E) (k : q.ker) (b : G) :
    h.lift x (k.val*b) = (h.r k).val * h.lift x b := by
  let t := h.s x
  let a : q.ker := ⟨t⁻¹*k.val*t,by
    simp [MonoidHom.mem_ker,show q k = 1 from k.property]⟩
  let c : p.ker := ⟨t⁻¹*(h.r k).val*t,by
    simp [MonoidHom.mem_ker,show p (h.r k) = 1 from (h.r k).property]⟩
  have he : h.r a = c := by
    apply h.unique
    change h.r a ^ m = c ^ m
    rw [h.root]
    apply Subtype.ext
    have hh := congrArg Subtype.val (h.root k)
    change (h.r k).val ^ m = k.val at hh
    change t⁻¹*k.val*t = (t⁻¹*(h.r k).val*t)^m
    simpa only [inv_inv,hh] using (conj_pow (i:=m) (a:=t⁻¹) (b:=(h.r k).val)).symm
  change t * (h.r (retract q h.onto (t⁻¹*(k.val*b)))).val =
    (h.r k).val * (t * _)
  have e : t⁻¹*(k.val*b) = a.val*(t⁻¹*b) := by
    change _ = t⁻¹*k.val*t*(t⁻¹*b); group
  rw [e,retract_mul,map_mul,he,Subgroup.coe_mul]
  change t * (t⁻¹ * (h.r k).val * t * _) = _
  unfold t; group

end Rooting

end ProfiniteFibres.Ordinary
