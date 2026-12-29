module

public import Proofs.Route
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public noncomputable section

namespace PadicBetti.Power.Grid

open FreeGroup (of)
variable {I A G : Type} [Group G] {m : ℕ} [NeZero m]

omit [NeZero m] in
lemma pick_inj (f : I ⊕ Core I A ↪ ZMod m) : Function.Injective (pick f) := by
  rintro (⟨i,b⟩|a) (⟨j,c⟩|x) <;> simp [pick]

def wiring (f : I ⊕ Core I A ↪ ZMod m) : FreeGroup (Hub I A) →* FreeGroup Bool :=
  (encode m).comp (FreeGroup.map (pick f))

lemma wiring_inj (f : I ⊕ Core I A ↪ ZMod m) : Function.Injective (wiring f) :=
  injective.comp (FreeGroup.map_injective (pick_inj f))

omit [NeZero m] in
lemma power {a : G} {n : ℕ} (e : a^n=1) (h : Nat.Coprime m n) {H : Subgroup G}
    (hm : a^m ∈ H) : a ∈ H := by
  have E := Nat.gcd_eq_gcd_ab m n
  rw [h.gcd_eq_one] at E
  have t := H.zpow_mem hm (m.gcdA n)
  have he := congrArg (fun z : ℤ => a^z) E
  simp only [Nat.cast_one,zpow_one,zpow_add,zpow_mul,zpow_natCast,e,one_zpow,mul_one] at he
  rwa [he]

lemma onto (ρ : FreeGroup Bool →* G) (hs : Function.Surjective ρ)
    (n : ℕ) (hn : ∀ b, ρ (of b)^n=1) (h : Nat.Coprime m n)
    (f : I ⊕ Core I A ↪ ZMod m) (e : I → FreeGroup A) (i : I) :
    Function.Surjective (ρ.comp ((wiring f).comp (branch e i))) := by
  let d := ρ.comp ((wiring f).comp (branch e i))
  let t := ρ (route (f (.inl i)))
  let C := (MulAut.conj t).toMonoidHom.comp d
  have hm (b : Bool) : ρ (of b)^m ∈ C.range := by
    let j : Fin 4 := if b then 0 else 1
    have H : wiring f (branch e i (of j)) = loopAt (f (.inl i)) b := by
      cases b <;> simp [j,wiring,branch,place,left,right,encode,pick]
    refine ⟨of j,?_⟩
    change t * ρ (wiring f (branch e i (of j))) * t⁻¹ = _
    rw [H,loopAt,map_mul,map_mul,map_inv,map_pow]
    unfold t
    group
  have H (x : FreeGroup Bool) : ρ x ∈ C.range := by
    induction x using FreeGroup.induction_on with
    | one => exact map_one ρ ▸ C.range.one_mem
    | of b => exact power (hn b) h (hm b)
    | inv_of b hb => rw [map_inv]; exact C.range.inv_mem hb
    | mul x y hx hy => rw [map_mul]; exact C.range.mul_mem hx hy
  intro z
  obtain ⟨x,hx⟩ := hs (MulAut.conj t z)
  have h' := H x
  rw [hx] at h'
  obtain ⟨y,hy⟩ := h'
  exact ⟨y,(MulAut.conj t).injective hy⟩

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [CompactSpace P]

/-- Every leaf can be required to generate every prescribed p-group
quotient simultaneously. The same choice of twists works for all levels. -/
theorem supply [Finite I] [Finite A] (p : ℕ) (hp : 0 < p)
    (e : I → FreeGroup A) (χ : FreeGroup Bool →* P) (hχ : Function.Injective χ)
    (R : ℕ → Type) [∀ n, Group (R n)] (red : ∀ n, P →* R n)
    (hr : ∀ n, Function.Surjective ((red n).comp χ))
    (ht : ∀ n b, red n (χ (of b)) ^ (p^n) = 1) :
    ∃ θ : Γ e →* P, Function.Injective θ ∧
      ∀ n i, Function.Surjective ((red n).comp (θ.comp (leaf e i))) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite A
  let k := Fintype.card (I ⊕ Core I A)
  let m := p*k+1
  have hm : Nat.Coprime m p := (Nat.coprime_mul_left_add_left 1 p k).mpr (Nat.coprime_one_left p)
  have : NeZero m := ⟨by unfold m; omega⟩
  obtain ⟨f⟩ : Nonempty (I ⊕ Core I A ↪ ZMod m) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [ZMod.card]; exact Nat.le_succ_of_le (Nat.le_mul_of_pos_left k hp))
  have : Countable (FreeGroup (Gen I A)) := FreeGroup.toWord_injective.countable
  have : Countable (Γ e) := (PresentedGroup.mk_surjective (rels e)).countable
  obtain ⟨θ,hθ,_,c,hc⟩ := embed e (χ.comp (wiring f)) (hχ.comp (wiring_inj f))
  refine ⟨θ,hθ,fun n i z => ?_⟩
  obtain ⟨x,hx⟩ := onto ((red n).comp χ) (hr n) _ (ht n) (hm.pow_right n) f e i
    ((red n (c i))⁻¹ * z * red n (c i))
  refine ⟨x,?_⟩
  change red n (θ (leaf e i x)) = _
  rw [hc,map_mul,map_mul,map_inv]
  change red n (χ (wiring f (branch e i x))) = _ at hx
  rw [MonoidHom.comp_apply,hx]
  group

end PadicBetti.Power.Grid
