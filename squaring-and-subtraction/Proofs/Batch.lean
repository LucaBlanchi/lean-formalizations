module

public import Proofs.Bank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charging the long run only once, regardless of the number of requested values. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {I : Type} {r M u v : I → ℕ} {x y w : I → ℤ} {R : Subring (I → ℤ)} {Y G : I → ℕ} {S T : Set ℕ} {L : List (I → ℤ)}


theorem gather (hl : ∀ x∈L, Cheap R Y G (mag x)) :
    ∃ (K : List (I → ℤ)) (d : ℕ), (∀ x∈K,x∈R) ∧ ∀ (i : I) (t : ℕ) (S : Set ℕ),
      Bag t S → 0∈S → Y i∈S → G i∈S → Holds K i S →
      ∃ s≤t+d,∃ T,S ⊆ T ∧ Bag s T ∧ Holds L i T := by
  induction L with
  | nil => exact ⟨[],0,by simp,fun _ t S h _ _ _ _ => ⟨t,le_rfl,S,Set.Subset.rfl,h,by simp [Holds]⟩⟩
  | cons x L ih =>
    obtain ⟨K,d,hK,h⟩ := hl x (by simp)
    obtain ⟨L',d',hL,k⟩ := ih (fun y hy => hl _ (by simp [hy]))
    refine ⟨K++L',d+d',?_,?_⟩
    · intro y hy;rcases List.mem_append.mp hy with hy|hy
      · exact hK _ hy
      exact hL _ hy
    intro i t S ht h₀ h₁ h₂ hu
    obtain ⟨s,hs,T,hT,hb,hx⟩ := h i t S ht h₀ h₁ h₂
      (fun z hz => hu _ (List.mem_append.mpr (Or.inl hz)))
    obtain ⟨l,hq,U,hU,hc,hv⟩ := k i s T hb (hT h₀) (hT h₁) (hT h₂)
      (fun z hz => hT (hu _ (List.mem_append.mpr (Or.inr hz))))
    refine ⟨l,by omega,U,hT.trans hU,hc,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hU hx
    exact hv _ hz

theorem Bank.ready (hb : Bank r R) {T : Subring (I → ℤ)}
    (hm : ∀ k, lift (baseAt M u k) ∈ R) (he : ∀ x∈T, Ready R M u (mag x)) :
    Bank (r+u) T := by
  intro L hL
  have hh : ∀ᶠ k : ℕ in Filter.atTop, ∀ x ∈ L, Cheap R (tall M u) (rest M u k) (mag x) :=
    (Filter.eventually_all_finite (List.finite_toSet L)).mpr (fun x hx => he _ (hL _ hx))
  obtain ⟨k,hk⟩ := hh.exists
  obtain ⟨K,d,hK,h⟩ := gather hk
  let V := baseAt M u k
  let b := lift V
  have h₁ : b+b ∈ R := R.add_mem (hm _) (hm _)
  have h₂ : b*b-b ∈ R := R.sub_mem (R.mul_mem (hm _) (hm _)) (hm _)
  obtain ⟨d',h'⟩ := hb (b::(b+b)::(b*b-b)::K) (by
    intro x hx;simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|hx
    · exact hm _
    · exact h₁
    · exact h₂
    exact hK _ hx)
  refine ⟨d'+1+d,?_⟩
  intro i
  obtain ⟨t,ht,S,hS,h₀,hs⟩ := h' i
  have ha : V i ∈ S := by simpa [b,mag_lift] using hs b (by simp)
  have hu : 2*V i ∈ S := by
    have e : mag (b+b) i = 2*V i := by
      change ((V i:ℤ)+V i).natAbs = 2*V i
      rw [←Nat.cast_add,Int.natAbs_natCast,two_mul]
    rw [←e];exact hs _ (by simp)
  have hv : V i^2-V i ∈ S := by
    have e : mag (b*b-b) i = V i^2-V i := by
      have := Nat.le_self_pow (by decide : (2:ℕ)≠0) (V i)
      change ((V i:ℤ)*V i-V i).natAbs = V i^2-V i
      rw [←sq,←Nat.cast_pow,←Nat.cast_sub this,Int.natAbs_natCast]
    rw [←e];exact hs _ (by simp)
  obtain ⟨U,hU,hc,hg⟩ := hS.grow h₀ hu hv (u i-k)
  have hd : V i^(2^(u i-k)) = tall M u i := by
    unfold V baseAt tall;rw [←pow_mul,←pow_add,show min (u i) k + (u i-k) = u i by omega]
  rw [hd] at hg
  have hy : V i ≤ tall M u i := by rw [←hd];exact Nat.le_self_pow (by positivity) _
  have ht' := hc.new hg (hU ha) (tall M u i) (Or.inl (Nat.sub_add_cancel hy).symm)
  obtain ⟨s,hq,Q,hQ,hb',hL'⟩ := h i _ _ ht' (.inr (hU h₀)) (.inl rfl) (.inr hg)
    (fun z hz => .inr (hU (hs _ (by simp [hz]))))
  refine ⟨s,?_,Q,hb',hQ (.inr (hU h₀)),hL'⟩
  rw [Pi.add_apply];omega

end AMC.Simulation
