module
public import Proofs.Projective
public import Proofs.PencilAction
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)
namespace G
variable {D} {d e : K}

variable (F : D.G d ≃* D.G e)
open Matrix

def multiplicity (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] :=
  Nat.gcd (Module.finrank (ZMod p) K) (bound p)
abbrev Types (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] :=
  {σ : K ≃ₐ[ZMod p] K // σ ^ multiplicity p K = 1}

theorem types_bound : Nat.card (Types p K) ≤ multiplicity p K := by
  classical
  have hp : 0 < multiplicity p K := Nat.gcd_pos_of_pos_left _ Module.finrank_pos
  let _ := Fintype.ofFinite (K ≃ₐ[ZMod p] K)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le hp

theorem period_σ :
    ∃ σ : Types p K, ∀ x, Inter F x (σ.val x) := by
  obtain ⟨σ,a,b,c,r,hσ,h,h'⟩ := galois F
  have hp : (σ ^ bound p) D.α = D.α := by
    let A : Matrix (Fin 2) (Fin 2) (ZMod p) := !![a,b;c,r]
    have hn : A.det ≠ 0 := by
      intro he
      simp [A,Matrix.det_fin_two] at he
      have hh := congrArg (algebraMap (ZMod p) K) he
      simp only [map_natCast,map_mul,map_sub,map_zero] at hh
      have H (s t : ℕ) (Hst : ((s : K)+t*D.α) * σ D.α = c+r*D.α) :
          (s : K) + t*D.α ≠ 0 → (s : K)*r = t*c → False := by
        intro hs he'
        have H1 : ((s : K)+t*D.α) * ((t : K) * σ D.α) = (s+t*D.α)*r := by
          linear_combination (t : K) * Hst - he'
        have H2 : ((s : K)+t*D.α) * ((s : K) * σ D.α) = (s+t*D.α)*c := by
          linear_combination (s : K) * Hst + D.α * he'
        have H0 (m n : ℕ) (h0 : (m : K)*σ D.α = n) : (m : K) = 0 := by
          have ht : (m : K)*D.α = n := by simpa using congrArg σ.symm h0
          have ht' := (D.not_base (-(n : ZMod p)) m (by
            rw [show algebraMap (ZMod p) K (-(n : ZMod p)) = -(n : K) from (map_neg (algebraMap (ZMod p) K) (n : ZMod p)).trans (congrArg Neg.neg (map_natCast _ _)),map_natCast,ht]; exact neg_add_cancel _)).2
          simpa using congrArg (algebraMap (ZMod p) K) ht'
        apply hs
        rw [H0 t r (mul_left_cancel₀ hs H1),H0 s c (mul_left_cancel₀ hs H2),zero_mul,zero_add]
      exact H a b h' h (by simpa [sub_eq_zero] using hh)
    let M := GeneralLinearGroup.mkOfDetNeZero A hn
    apply period σ D.α M
    · change algebraMap (ZMod p) K (a : ZMod p) + algebraMap (ZMod p) K (b : ZMod p) * D.α ≠ 0
      simpa using h
    · change algebraMap (ZMod p) K (c : ZMod p) + algebraMap (ZMod p) K (r : ZMod p)*D.α =
        (algebraMap (ZMod p) K (a : ZMod p) + algebraMap (ZMod p) K (b : ZMod p)*D.α) * σ D.α
      simpa using h'.symm
  have hf : σ ^ bound p = 1 := by
    have H := D.B.algHom_ext (f := (σ ^ bound p).toAlgHom) (g := (1 : K ≃ₐ[ZMod p] K).toAlgHom) hp
    exact AlgEquiv.ext (fun x => DFunLike.congr_fun H x)
  have he : σ ^ Module.finrank (ZMod p) K = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  exact ⟨⟨σ,pow_gcd_eq_one.mpr ⟨he,hf⟩⟩,hσ⟩

theorem same_type {t : K} (J : D.G t ≃* D.G e)
    {σ : Types p K} (h : ∀ x, Inter F x (σ.val x)) (h' : ∀ x, Inter J x (σ.val x)) :
    ∀ x, Inter (F.trans J.symm) x x := by
  have hi (v : V p K) : induced J (induced (F.trans J.symm) v) = induced F v := by
    rw [show induced (F.trans J.symm) v = induced J.symm (induced F v) from
      (vF J.symm (F (raw v))).symm,ind_inverse]
  intro x v
  apply Function.LeftInverse.injective (f := induced J) (g := induced J.symm) (fun v => ind_inverse J.symm v)
  rw [hi,h x,h' x,hi]

