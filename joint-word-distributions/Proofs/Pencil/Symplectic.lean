module
public import Proofs.Pencil.Events
public import Mathlib.LinearAlgebra.Eigenspace.Basic
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def GoodForm (D : Form K V) := Function.Injective D.val

theorem bad_form {D : Form K V} (h : ¬ GoodForm D) :
    ∃ x : V, D.val x = 0 ∧ x ≠ 0 := by
  unfold GoodForm Function.Injective at h
  push Not at h
  obtain ⟨x,y,hxy,ne⟩ := h
  exact ⟨x-y,by rw [map_sub,hxy,sub_self],sub_ne_zero.mpr ne⟩

theorem eigen_bound [Finite K] [FiniteDimensional K V] (J : Form K V) (hj : GoodForm J)
    (D : Form K V) :
    num (fun t : K => ¬ GoodForm (D + t • J)) ≤ finrank K V := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective J.val (LinearMap.ker_eq_bot.mpr hj)
  let I := {t : K // ¬ GoodForm (D + t • J)}
  let := Fintype.ofFinite I
  let L : End K V := g.comp D.val
  have he (t : I) : ∃ x, L.HasEigenvector (-t.val) x := by
    obtain ⟨x,hx,ne⟩ := bad_form t.property
    refine ⟨x,End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_,ne⟩⟩
    change D.val x + t.val • J.val x = 0 at hx
    have hu : g (J.val x) = x := LinearMap.congr_fun hg x
    change g (D.val x) = _
    rw [eq_neg_of_add_eq_zero_left hx,map_neg,map_smul,hu,neg_smul]
  choose v hv using he
  change Nat.card I ≤ _
  rw [Nat.card_eq_fintype_card]
  exact (L.eigenvectors_linearIndependent' (fun t : I => -t.val)
    (fun _ _ h => Subtype.ext (neg_injective h)) v hv).fintype_card_le_finrank

theorem form_bound [Finite K] [Finite V] [FiniteDimensional K V] (J : Form K V) (hj : GoodForm J) :
    (Nat.card K - finrank K V) * Nat.card (Form K V) ≤
      Nat.card K * num (GoodForm (K := K) (V := V)) := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite (Form K V)
  let P (D : Form K V) := ¬ GoodForm D
  have hh (t : K) : ∑ D : Form K V, flag (P (D + t • J)) = num P := by
    rw [sum_flag]
    exact num_comp (Equiv.addRight (t • J)) P
  have he : Nat.card K * num P ≤ finrank K V * Nat.card (Form K V) := by
    calc
      _ = ∑ t : K, ∑ D : Form K V, flag (P (D + t • J)) := by simp [hh,Nat.card_eq_fintype_card]
      _ ≤ _ := by
        rw [Finset.sum_comm]
        simp_rw [sum_flag]
        simpa [P,Nat.card_eq_fintype_card,mul_comm] using
          Finset.sum_le_sum (s := Finset.univ) (fun D _ => eigen_bound J hj D)
  have he' := congrArg (Nat.card K * ·) (num_all (GoodForm (K := K) (V := V)))
  rw [Nat.mul_add] at he'
  rw [Nat.sub_mul]
  change Nat.card K * _ + Nat.card K * num P = _ at he'
  omega

def standard (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    Form K (V × Dual K V) :=
  ⟨LinearMap.mk₂ K (fun x y : V × Dual K V => x.2 y.1 - y.2 x.1)
     (by intros; simp; ring) (by intros; simp; ring)
     (by intros; simp; ring) (by intros; simp; ring),fun x => by simp⟩

theorem standard_good : GoodForm (standard K V) := by
  intro x y he
  refine Prod.ext ?_ (LinearMap.ext fun v => ?_)
  · by_contra hc
    obtain ⟨g,hg⟩ := Projective.exists_dual_eq_one K (sub_ne_zero.mpr hc)
    have hi := LinearMap.congr_fun he (0,g)
    simp [standard] at hi
    simp [map_sub,hi] at hg
  simpa [standard] using LinearMap.congr_fun he (v,0)

end WordTests.Pencil
