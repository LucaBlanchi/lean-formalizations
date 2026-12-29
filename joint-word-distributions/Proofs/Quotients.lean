module
public import Proofs.Test

@[expose] public section
noncomputable section
namespace WordTests
open Function Finset

variable {G H Q U : Type} [Group G] [Group H] [Group Q] [Group U]

instance homFinite [Finite G] [Finite Q] : Finite (G →* Q) :=
  Finite.of_injective (fun f => (f : G → Q)) (fun _ _ h => DFunLike.coe_injective h)

def through (p : U →* G) (hp : Surjective p) :
    Epi G Q ≃ {q : Epi U Q // p.ker ≤ q.val.ker} := by
  let f : Epi G Q → {q : Epi U Q // p.ker ≤ q.val.ker} :=
    fun t => ⟨⟨t.val.comp p,t.property.comp hp⟩,fun x hx => by
      change t.val (p x) = 1; rw [show p x = 1 from hx,map_one]⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    exact Subtype.ext ((MonoidHom.cancel_right hp).mp
      (congrArg (fun q => q.val.val) h))
  · rintro ⟨⟨q,hq⟩,he⟩
    let l := p.liftOfSurjective hp (G₃ := Q)
    let t := l ⟨q,he⟩
    have e : t.comp p = q := congrArg Subtype.val (l.symm_apply_apply ⟨q,he⟩)
    have ht : Surjective t := by
      intro y
      obtain ⟨x,rfl⟩ := hq y
      exact ⟨p x,DFunLike.congr_fun e x⟩
    exact ⟨⟨t,ht⟩,Subtype.ext (Subtype.ext e)⟩

theorem compatible (p : U →* G) (Q : Type) [Group Q] :
    Nat.card {q : Epi U Q // p.ker ≤ q.val.ker} = epis p.range Q := by
  have hn := Nat.card_congr (through (Q := Q) p.rangeRestrict p.rangeRestrict_surjective)
  rw [MonoidHom.ker_rangeRestrict] at hn
  exact hn.symm

def score (r : ℕ) (Q G : Type) [Group Q] [Group G] :=
  (epis G Q : ℝ) / power r G

variable [Finite U] [Finite G] [Finite Q] {r : ℕ}

theorem avg_total_comm {X Y : Type} [Finite X] [Finite Y] (f : X → Y → ℝ) :
    avg (fun x => total (f x)) = total (fun y => avg fun x => f x y) := by
  let := Fintype.ofFinite Y
  simp only [total_sum]
  exact avg_sum_comm _ f

theorem epi_average (p : U →* G) {f : (Fin r → Q) → ℝ} (hf : Cancels f) :
    avg (fun w => δ (lift r p w) * total (fun q : Epi U Q => f (lift r q.val w))) =
    score r Q p.range * f 1 := by
  classical
  let := Fintype.ofFinite (Epi U Q)
  simp only [total_sum,mul_sum,avg_sum_comm]
  let P (q : Epi U Q) := p.ker ≤ q.val.ker
  let c := f 1 / power r p.range
  have e (q : Epi U Q) : avg (fun w => δ (lift r p w) * f (lift r q.val w)) =
      if P q then c else 0 := by
    have hh := test_kernel p q.val q.property hf
    by_cases h : P q
    · rw [ite_eq_left h]; exact hh.trans (ite_eq_left h)
    · rw [ite_eq_right h]; exact hh.trans (ite_eq_right h)
  simp only [e]
  rw [← sum_filter,sum_const,nsmul_eq_mul,← Fintype.card_subtype P,
    ← Nat.card_eq_fintype_card,compatible]
  unfold score c
  ring

end WordTests
