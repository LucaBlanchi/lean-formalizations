module

public import Proofs.TwistPolynomial

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

structure Code (σ : Act G N) where
  W : Type
  X : Type
  [ag : AddCommGroup W]
  [ax : AddCommGroup X]
  [fin : IsNoetherian ℤ W]
  f : W →+ (X →+ X)
  b : X →+ N
  onto : Function.Surjective b
  spans : ∀ g, ∃ w, ∀ a, b (f w a) = op σ g (b a)

attribute [instance] Code.ag Code.ax Code.fin

lemma Code.quot (h : Code ρ) (b : M →+ N) (hb : Function.Surjective b) (hi : Inter ρ σ b) :
    Nonempty (Code σ) := by
  refine ⟨{ W := h.W, X := h.X, f := h.f, b := b.comp h.b, onto := hb.comp h.onto, spans := ?_ }⟩
  intro g; obtain ⟨w,hw⟩ := h.spans g
  exact ⟨w,fun a => (congrArg b (hw a)).trans (DFunLike.congr_fun (hi g) (h.b a))⟩

lemma Code.weight (h : Code σ) (z : G) (hc : ∀ a, Commute (σ z) (σ a))
    (l : ℕ) (hl : 1 < l) : Nonempty (Weight σ z l) := by
  choose x hx using fun i : ℕ => h.spans (z⁻¹^i)
  obtain ⟨c,d,hd,he⟩ := weight_aux z l h.f h.b h.onto x hx hc
  let k := (l:ℤ)*c - 1
  have hn : k ≠ 0 := by
    intro hk
    have hu : (l:ℤ) ∣ 1 := ⟨c,(sub_eq_zero.mp hk).symm⟩
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) hl) (by exact_mod_cast hu)
  have he' (a) : d (l • a - op σ z a) = k • a := by
    unfold k; rw [he,sub_zsmul,one_zsmul,sub_eq_add_neg]
  by_cases hk : 0 ≤ k
  · refine ⟨k.natAbs,Int.natAbs_ne_zero.mpr hn,d,hd,?_⟩
    intro a; rw [he',← natCast_zsmul,Int.natCast_natAbs,abs_of_nonneg hk]
  refine ⟨k.natAbs,Int.natAbs_ne_zero.mpr hn,(-1:ℤ) • d,hd.zsmul _,?_⟩
  intro a
  rw [AddMonoidHom.smul_apply,he',← mul_zsmul,neg_one_mul,
    ← natCast_zsmul,Int.natCast_natAbs,abs_of_nonpos (le_of_not_ge hk)]

end ProfiniteFibres.Ordinary.Twisted
