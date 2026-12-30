module
public import Proofs.Wilson.Track

@[expose] public noncomputable section
namespace WordTests.Wilson
open Function Module Pencil
open scoped Classical commutatorElement

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  [Module F W] {a b : Net F V W} {s r : ℕ}

theorem perp (x : Fin s → V) (hs : s < finrank F V) :
    ∃ f : Dual F V, f ≠ 0 ∧ ∀ i, f (x i) = 0 := by
  let m : Dual F V →ₗ[F] (Fin s → F) := LinearMap.pi fun i => Dual.eval F V (x i)
  by_contra! h
  have inj : Injective m := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f he
    by_contra hn
    obtain ⟨i,hi⟩ := h f hn
    exact hi (congrFun he i)
  have he := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq,finrank_pi,Fintype.card_fin] at he
  exact hs.not_ge he

def hit (x : Fin s → V) (f : Dual F V) : ℝ :=
  if f ≠ 0 ∧ ∀ i, f (x i) = 0 then 1 else 0

variable [Finite (Dual F V)]

def freq (F : Type) [Field F] [Module F V] [Finite (Dual F V)] (x : Fin s → V) :=
  avg (hit (F := F) x)

theorem freq_pos (hs : s < finrank F V) (x : Fin s → V) : 0 < freq F x := by
  obtain ⟨f,hf,hx⟩ := perp x hs
  let := Fintype.ofFinite (Dual F V)
  rw [freq,avg_sum]
  apply div_pos _ (by exact_mod_cast Nat.card_pos)
  exact Finset.sum_pos' (fun y _ => by unfold hit; split <;> norm_num)
    ⟨f,Finset.mem_univ _,by simp [hit,hf,hx]⟩

theorem freq_inv (P : V ≃ₗ[F] V) (x : Fin s → V) :
    freq F (P ∘ x) = freq F x := by
  apply avg_equiv P.dualMap.toEquiv
  intro f
  simp [hit,LinearEquiv.dualMap_apply]

def valAt (x : Fin s → Box a) (w : Words s r) :=
  δ (lift r (FreeGroup.lift x) w)

def base (x : Fin s → Box a) : Fin s → V := fun i => (x i).x

def part (w : Words s r) (f : Dual F V) (x : Fin s → Box a) : ℝ :=
  hit (base x) f * (valAt x w / freq F (base x))

variable [Finite V] [Finite (Dual F W)]
theorem law (hs : s < finrank F V) (w : Words s r) :
    prob (Box a) w = avg (fun f => avg (part (a := a) w f)) := by
  unfold prob
  rw [avg_comm (fun f => part (a := a) w f)]
  apply avg_congr
  intro x
  change valAt x w = _
  unfold part
  rw [avg_mul,← freq,mul_div_cancel₀ _ (freq_pos hs _).ne']

theorem law_eq (hs : s < finrank F V)
    (localIso : ∀ f : Dual F V, f ≠ 0 → ∃ P : V ≃ₗ[F] V, (∀ x, f (P x) = f x) ∧
      ∀ x y, f x = 0 → f y = 0 → bracket b (P x) (P y) = bracket a x y) (w : Words s r) :
    prob (Box a) w = prob (Box b) w := by
  rw [law hs, law hs]
  apply avg_congr
  intro f
  by_cases hf : f = 0
  · subst f
    let := Fintype.ofFinite (Fin s → Box a)
    let := Fintype.ofFinite (Fin s → Box b)
    simp [avg_sum,part,hit]
  obtain ⟨P,hP,h⟩ := localIso f hf
  apply avg_equiv (Equiv.piCongrRight fun _ => carry a b P)
  intro x
  change part w f x = part w f (carry a b P ∘ x)
  unfold part
  have e : base (carry a b P ∘ x) = P ∘ base x := rfl
  rw [e,freq_inv]
  by_cases hx : ∀ i, f (base x i) = 0
  · have ee : valAt (carry a b P ∘ x) w = valAt x w := solves h x hx w
    simp [hit,hP,ee]
  · simp [hit,hP,hx]

end WordTests.Wilson
