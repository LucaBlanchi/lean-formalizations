module

public import Proofs.Compact

@[expose] public noncomputable section

namespace TwoProfiles.Tests

open Finset Classical MvPolynomial

/-- A direct product with bounded factors over a fixed base group. -/
structure Pack (Q : Type) [Group Q] (m b : ℕ) where
  ι : Type
  [idx : Fintype ι]
  U : ι → Act Q
  killed : ∀ i, (U i).Killed m
  small : ∀ i, Nat.card (U i) ≤ b
attribute [instance] Pack.idx

namespace Pack
variable {Q T : Type} [Group Q] [Group T] {m b : ℕ}

abbrev Mod (x : Pack Q m b) := Act.pi x.U
abbrev GroupOf (x : Pack Q m b) := x.Mod.Split

def tag (x : Pack Q m b) (i : x.ι) := (x.U i).code (x.small i) (fun _ _ => 1)
def mult (x : Pack Q m b) (k : Tables Q b) := (univ.filter (fun i => x.tag i = k)).card

def values (x : Pack Q m b) (z : Tables Q b × Pr m) : ℤ :=
  (z.2.val : ℤ) ^ x.mult z.1

variable [Finite Q]

theorem formula (hm : m ≠ 0) (f : Act Q → ℕ)
    (hf : ∀ A : Act Q, A.Killed m → Smooth m (f A))
    (he : ∀ (A C : Act Q) (e : A ≃* C), A.Respects C e → f A = f C) :
    Poly values (fun x : Pack Q m b => ((∏ i, f (x.U i) : ℕ) : ℤ)) := by
  let _ := Fintype.ofFinite Q
  have rep (k : Tables Q b) : ∃ n : ℕ, Smooth m n ∧
      ∀ (x : Pack Q m b) (i : x.ι), x.tag i = k → f (x.U i) = n := by
    by_cases h : ∃ (x : Pack Q m b) (i : x.ι), x.tag i = k
    · obtain ⟨x,i,rfl⟩ := h
      refine ⟨f (x.U i),hf _ (x.killed i),fun y j h => ?_⟩
      obtain ⟨e,hr,_⟩ := Act.code_eq h
      exact he _ _ e hr
    · refine ⟨1,⟨Nat.one_pos,fun p hp h => ?_⟩,fun x i he => False.elim (h ⟨x,i,he⟩)⟩
      exact False.elim (hp.ne_one (Nat.eq_one_of_dvd_one h))
  choose n hn hr using rep
  refine ⟨∏ k, ∏ p : Pr m, X (k,p) ^ (n k).factorization p.val,fun x => ?_⟩
  dsimp only
  rw [map_prod, Nat.cast_prod,← prod_fiberwise univ x.tag (fun i => (f (x.U i) : ℤ))]
  apply prod_congr rfl
  intro k _
  rw [map_prod]
  calc
    _ = ∏ p : Pr m, ((p.val : ℤ) ^ (n k).factorization p.val) ^ x.mult k := by
      apply prod_congr rfl
      intro p _
      rw [map_pow,eval_X]
      exact pow_right_comm _ _ _
    _ = (n k : ℤ) ^ x.mult k := by
      have et := congrArg (Nat.cast : ℕ → ℤ) ((hn k).expand hm)
      simp only [Nat.cast_prod,Nat.cast_pow] at et
      rw [prod_pow,← et]
    _ = _ := by
      dsimp [mult]
      rw [← prod_const]
      apply prod_congr
      · ext; simp
      intro i hi
      rw [hr k x i (mem_filter.mp hi).2]

variable [Finite T]

theorem leftPoly (hm : m ≠ 0) (T : Type) [Group T] [Finite T] :
    Poly values (fun x : Pack Q m b => (hL x.GroupOf T : ℤ)) := by
  let _ := Fintype.ofFinite (T →* Q)
  simp only [GroupOf,Mod,Act.left_count,Act.left_pi,Nat.cast_sum]
  exact Poly.sum univ (fun r (x : Pack Q m b) => ((∏ i, (x.U i).left r : ℕ) : ℤ)) fun r =>
    formula hm (fun A => A.left r) (fun A h => A.left_smooth r h)
      (fun A _ e hr => A.left_iso r e hr)

theorem rightPoly (hm : m ≠ 0) (T : Type) [Group T] [Finite T] :
    Poly values (fun x : Pack Q m b => (hR x.GroupOf T : ℤ)) := by
  let _ := Fintype.ofFinite (Q →* T)
  let _ := Fintype.ofFinite (Ab T)
  let g (B : Ab T) (x : Pack Q m b) := (Nat.card {f // x.Mod.image f = B} : ℤ)
  have aux (B : Ab T) : Poly values (∑ C ∈ down B, g C) := by
    have e : (∑ C ∈ down B, g C) =
        fun x : Pack Q m b => (Nat.card (x.Mod.Restricted B) : ℤ) := by
      funext x
      simp only [Finset.sum_apply,g,← Nat.cast_sum,← card_at_most]
    rw [e]
    simp only [Mod,Act.right_count,Act.right_pi,Nat.cast_sum]
    exact Poly.sum univ (fun r (x : Pack Q m b) => ((∏ i, (x.U i).right r B : ℕ) : ℤ)) fun r =>
      formula hm (fun A => A.right r B) (fun A h => A.right_smooth r B h)
        (fun A _ e hr => A.right_iso r B e hr)
  have h := invert (Poly values) (Poly.zero _) Poly.add Poly.sub g aux
  have e : (fun x : Pack Q m b => (hR x.GroupOf T : ℤ)) =
      (fun x => ∑ B, g B x) := by
    funext x
    rw [hR,card_sum (x.Mod.image (T := T)),Nat.cast_sum]
  rw [e]
  exact Poly.sum univ g h

end Pack
end TwoProfiles.Tests
