module

public import Proofs.Singular

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain
variable {K : Family} {m n : ℕ}

theorem dual_estimate (x : C K n) (h : Co K n) (z : Closed h)
    {c : ℝ} (hc : 0 < c) (hb : BoundedBy h c) :
    |h x| ≤ c * volume K n x := by
  let W := LinearMap.range (bd K n)
  by_contra! hlt
  obtain ⟨y,hy,hy'⟩ := Submodule.Quotient.norm_mk_lt (W.mkQ x)
    (show 0 < |h x| / c - volume K n x by rw [sub_pos,lt_div_iff₀' hc]; exact hlt)
  have he : W.mkQ (y - x) = 0 := by rw [map_sub, show W.mkQ y = W.mkQ x from hy, sub_self]
  obtain ⟨b,hb'⟩ := (Submodule.Quotient.mk_eq_zero W).mp he
  have heq := z b
  rw [hb',map_sub, sub_eq_zero] at heq
  have le : ‖h y‖ ≤ c * ‖y‖ := Chain.bound (fun a => by rw [Real.norm_eq_abs]; exact hb a) _
  rw [Real.norm_eq_abs,heq] at le
  have ht : ‖y‖ < |h x| / c := by
    change ‖y‖ < volume K n x + _ at hy'
    linarith
  exact not_lt_of_ge le ((lt_div_iff₀' hc).mp ht)

def sgn (σ : Perm (Fin n)) : ℝ := ((Perm.sign σ : ℤ) : ℝ)

theorem sgn_mul (σ τ : Perm (Fin n)) : sgn (σ * τ) = sgn σ * sgn τ := by
  simp [sgn]

theorem sgn_abs (σ : Perm (Fin n)) : |sgn σ| = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [sgn,h]

def mass (n : ℕ) : ℝ := Fintype.card (Perm (Fin n))

theorem mass_pos (n : ℕ) : 0 < mass n := by unfold mass; exact_mod_cast Fintype.card_pos

theorem mass_succ (n : ℕ) : mass (n+1) = ((n:ℝ)+1) * mass n := by
  simp [mass,Fintype.card_perm,Nat.factorial_succ]

def alt (K : Family) (n : ℕ) : C K n →ₗ[ℝ] C K n :=
  Chain.bind (fun x => (mass n)⁻¹ • ∑ σ : Perm (Fin n), sgn σ • basis (K.res x σ))

theorem alt_basis (x : K.obj n) : alt K n (basis x) =
    (mass n)⁻¹ • ∑ σ : Perm (Fin n), sgn σ • basis (K.res x σ) := bind_basis _ _

theorem alt_swap (x : K.obj n) (i j : Fin n) (ne : i ≠ j) :
    alt K n (basis (K.res x (swap i j))) = - alt K n (basis x) := by
  rw [alt_basis,alt_basis,← smul_neg,← sum_neg_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (swap i j)) _ _ ?_
  intro σ
  have h : sgn (swap i j) = -1 := by simp [sgn,Perm.sign_swap ne]
  change _ = -(sgn (swap i j * σ) • basis (K.res x (swap i j * σ)))
  rw [K.compose,sgn_mul,h,neg_one_mul,neg_smul,neg_neg]
  rfl

theorem alt_norm (x : K.obj n) : ‖alt K n (basis x)‖ ≤ 1 := by
  rw [alt_basis,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (mass_pos n)),
    inv_mul_le_iff₀ (mass_pos n), mul_one]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_smul,Real.norm_eq_abs,sgn_abs,mass]

theorem alt_zero (x : C K 0) : alt K 0 x = x := by
  have h : alt K 0 = LinearMap.id := by
    apply lin_ext
    intro y
    rw [alt_basis, Fintype.sum_unique, show (default : Perm (Fin 0)) = 1 from Subsingleton.elim _ _]
    simp [sgn,mass,K.identity]
  rw [h]; rfl

end
end ProductVolume.Singular
