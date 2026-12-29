module

public import Proofs.ChainTrace

@[expose] public section

namespace ZeroSeminorm.Cut

open Diagonal Diagonal.Amalgam Digits
open scoped Classical
noncomputable section

variable {E H G J R : Type} [Group E] [Group H] [Group G] [Group J] [CommRing R]

def retract (E : Type) [Group E] : Double E →* E :=
  Monoid.CoprodI.lift fun b => if b then 1 else MonoidHom.id E

def channel (E : Type) [Group E] (b : Bool) : Q (Double E) →* E :=
  (retract E).comp ((Pi.evalMonoidHom (fun _ : Bool => Double E) b).comp
    (Pi.evalMonoidHom (fun _ : I => Bool → Double E) 0))

def difference (E R : Type) [Group E] [CommRing R] : Map R E (Q (Double E)) := fun n =>
  pushed R (channel E false) n - pushed R (channel E true) n

theorem difference_natural : Natural (difference E R) := by
  intro n x
  simp only [difference,LinearMap.sub_apply,map_sub,pushed_lower]

theorem difference_zero (i : I) (x : Double E) :
    channel E false (edge i x) = channel E true (edge i x) := rfl

theorem difference_quiet (i : I) : Quiet (edge i).range (difference E R) := by
  intro n t h
  have he : channel E false ∘ t = fun a =>
      (channel E false (t 0) * (channel E true (t 0))⁻¹) * (channel E true ∘ t) a := by
    funext a
    obtain ⟨x,hx⟩ := h a
    have hh := difference_zero i x
    rw [hx,map_mul,map_mul,map_inv,map_inv] at hh
    rw [Function.comp_apply,Function.comp_apply,mul_assoc,←hh,mul_inv_cancel_left]
  rw [difference,LinearMap.sub_apply,pushed_simplex,pushed_simplex,he,
    simplex_inv _ (channel E true ∘ t),sub_self]

theorem difference_on (n : ℕ) (t : Fin (n+1) → E) :
    difference E R n (simplex R (embedding E ∘ t)) =
      simplex R t - simplex R (fun _ => 1 : Fin (n+1) → E) := by
  have hf : channel E false ∘ embedding E ∘ t = t := by
    funext i
    change retract E (inc false (t i)) = _
    rw [retract,inc,Monoid.CoprodI.lift_of]
    rfl
  have ht : channel E true ∘ embedding E ∘ t = fun _ => 1 := by
    funext i
    change retract E (inc true (t i)) = _
    rw [retract,inc,Monoid.CoprodI.lift_of]
    rfl
  rw [difference,LinearMap.sub_apply,pushed_simplex,pushed_simplex,hf,ht]

structure Prepared (e : Q (Double E) →* H) (T : Map R E H) : Prop where
  inj : Function.Injective e
  natural : Natural T
  quiet : ∀ i, Quiet (e.comp (edge i)).range T
  back : ∀ n, ∀ t : Fin (n+1) → E,
    T n (simplex R ((e.comp (embedding E)) ∘ t)) =
      simplex R t - simplex R (fun _ => 1 : Fin (n+1) → E)

theorem initial : Prepared (MonoidHom.id (Q (Double E))) (difference E R) :=
  ⟨Function.injective_id,difference_natural,difference_quiet,difference_on⟩

theorem next {e : Q (Double E) →* H} {T : Map R E H} (h : Prepared e T)
    (i : I) {v : Double E →* J} (hv : Function.Injective v) :
    ∃ U : Map R E _, Prepared (attach e i v) U := by
  let u := e.comp (edge i)
  let d := cut (u:=u) (h.inj.comp (edge_inj i)) hv
  let p := enter u v
  refine ⟨d.lift T,d.inj.comp h.inj,d.lift_natural h.natural (h.quiet i),?_,?_⟩
  · intro j n t ht
    let s := e.comp (edge j)
    choose a ha using (show ∀ k, ∃ a : Double E, p (s a) = (t 0)⁻¹*t k from
      fun k => ht k)
    have he : t = fun k => t 0 * (enter u v ∘ s ∘ a) k :=
      funext fun k => by change t k = t 0 * p (s (a k));rw [ha,mul_inv_cancel_left]
    rw [he,simplex_inv _ (enter u v ∘ s ∘ a),d.restrict (h.quiet i)]
    apply h.quiet j
    intro k
    exact ⟨(a 0)⁻¹*a k,by rw [map_mul,map_inv];rfl⟩
  · intro n t
    exact (d.restrict (h.quiet i) _).trans (h.back n t)

/-- Chain-level splitting in all degrees, including degree zero. -/
def split (j : E →* H) (R : Type) [CommRing R] :=
  ∃ T : Map R E H, Natural T ∧ ∀ n x, T n (pushed R j n x) = x

theorem Prepared.section {e : Q (Double E) →* H} {T : Map R E H} (h : Prepared e T) :
    split (e.comp (embedding E)) R := by
  refine ⟨fun n => T n + pushed R (1 : H →* E) n,?_,?_⟩
  · intro n x
    rw [LinearMap.add_apply,h.natural n,pushed_lower,LinearMap.add_apply,map_add]
  · intro n
    suffices he : (T n + pushed R (1 : H →* E) n).comp
        (pushed R (e.comp (embedding E)) n) = LinearMap.id from LinearMap.congr_fun he
    apply on_simplex
    intro t
    rw [LinearMap.comp_apply,LinearMap.add_apply,pushed_simplex,h.back,pushed_simplex]
    exact sub_add_cancel _ _

set_option maxHeartbeats 800000 in
theorem split_star {J : I → Type} [∀ i, Group (J i)] (v : ∀ i, Double E →* J i)
    (hv : ∀ i, Function.Injective (v i)) (R : Type) [CommRing R] :
    split ((star v).comp (embedding E)) R := by
  obtain ⟨_,h₀⟩ := next (R:=R) initial 0 (hv 0)
  obtain ⟨_,h₁⟩ := next h₀ 1 (hv 1)
  obtain ⟨_,h₂⟩ := next h₁ 2 (hv 2)
  exact h₂.section

end
end ZeroSeminorm.Cut
