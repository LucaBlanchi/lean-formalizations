module

public import Proofs.Independence
public import Proofs.RankFour

@[expose] public noncomputable section

namespace ProfiniteFibres.FreeBase
open Classical

variable {G H : Type} [Group G] [Group H] {U : Subgroup G} {x y : G}

def Across (U : Subgroup G) (x y : G) :=
  ∀ a ∈ U, ∀ b ∈ U, Commute (MulAut.conj a x) (MulAut.conj b y)

lemma across (h : ∀ g ∈ U, x * (g*y*g⁻¹) = (g*y*g⁻¹) * x) : Across U x y := by
  intro a ha b hb
  have he : Commute x (MulAut.conj (a⁻¹*b) y) := h _ (U.mul_mem (U.inv_mem ha) hb)
  have he' := he.map (MulAut.conj a)
  rwa [← MulAut.mul_apply,← map_mul,mul_inv_cancel_left] at he'

lemma Across.symm (h : Across U x y) : Across U y x :=
  fun a ha b hb => (h b hb a ha).symm

lemma Across.comm (h : Across U x y) : Commute x y := by
  simpa using h 1 U.one_mem 1 U.one_mem

lemma Across.orbit (h : Across U x y) (a : G) (ha : a ∈ U) :
    Across U (MulAut.conj a x * x⁻¹) y := by
  intro b hb c hc
  rw [map_mul,map_inv,← MulAut.mul_apply,← map_mul]
  exact (h _ (U.mul_mem hb ha) _ hc).mul_left (h _ hb _ hc).inv_left

lemma Across.image (h : Across U x y) (p : G →* H) :
    Across (U.map p) (p x) (p y) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  simpa [MulAut.conj_apply] using (h _ ha _ hb).map p

lemma Across.elim (h : Across U x y) [U.FiniteIndex] (hi : Independent G) :
    x = 1 ∨ y = 1 := by
  apply hi U
  intro g hg
  simpa [MulAut.conj_apply] using (h 1 U.one_mem g hg).eq

lemma Across.pull (p : H →* G) (hp : Function.Injective p) {a b : H}
    (h : Across U (p a) (p b)) : Across (U.comap p) a b := by
  intro u hu v hv
  apply hp
  simpa only [MulAut.conj_apply,map_mul,map_inv] using (h _ hu _ hv).eq

def Centralizes (U : Subgroup G) (j : H →* G) (x : G) :=
  ∀ g ∈ U.comap j, Commute (j g) x

lemma dichotomy {Q : Type} [Group Q] (p : G →* Q) (j : H →* G)
    (hj : Function.Injective j) (he : ∀ g, p g = 1 ↔ ∃ z, j z = g)
    (hi : Independent H) [U.FiniteIndex] (h : Across U x y) :
    Centralizes U j x ∨ Centralizes U j y := by
  have step (x : G) (hx : ¬Centralizes U j x) :
      ∃ (a : G) (_ : a ∈ U) (v : H), j v = MulAut.conj a x * x⁻¹ ∧ v ≠ 1 := by
    unfold Centralizes at hx
    push Not at hx
    obtain ⟨u,hu,hn⟩ := hx
    have hu' : p (j u) = 1 := (he _).mpr ⟨_,rfl⟩
    obtain ⟨v,hv⟩ := (he (MulAut.conj (j u) x * x⁻¹)).mp (by simp [MulAut.conj_apply,hu'])
    refine ⟨_,hu,v,hv,fun e => hn ?_⟩
    rw [e,map_one,eq_comm,mul_inv_eq_one,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hv
    exact hv
  by_contra! hn
  obtain ⟨a,ha,v,hv,hv'⟩ := step x hn.1
  obtain ⟨b,hb,w,hw,hw'⟩ := step y hn.2
  have hh : Across U (j v) (j w) := by
    rw [hv,hw]; exact ((h.orbit _ ha).symm.orbit _ hb).symm
  exact hw' (((Across.pull j hj hh).elim hi).resolve_left hv')

open SemidirectProduct
variable {α : H →* MulAut G}

lemma semidirect_ker (w : SemidirectProduct G H α) :
    rightHom w = 1 ↔ ∃ z, inl z = w := by
  rcases w with ⟨a,b⟩
  change b = 1 ↔ _
  constructor
  · intro h; subst b; exact ⟨a,rfl⟩
  rintro ⟨x,hx⟩
  exact (congrArg SemidirectProduct.right hx).symm

lemma alternative {W : Subgroup (SemidirectProduct G H α)} [W.FiniteIndex]
    (hi : Independent G) {u v : SemidirectProduct G H α} (h : Across W u v) :
    Centralizes W inl u ∨ Centralizes W inl v :=
  dichotomy rightHom _ inl_injective semidirect_ker hi h

end ProfiniteFibres.FreeBase
