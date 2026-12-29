module

public import Proofs.LiftCore
public import Proofs.ProjectiveLift

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

namespace Lift

theorem surj (x : singular n _⦋m⦌) : ∃ s : Lift n m, s.down = x := by
  let e := (TopCat.of (Space n)).toSSetObjEquiv (Opposite.op ⦋m⦌)
  obtain ⟨v,hv,hn,he⟩ := hasLift (e x) (e x).continuous
  refine ⟨⟨v,hv,hn⟩, ?_⟩
  apply e.injective
  unfold down e
  rw [Equiv.apply_symm_apply]
  exact ContinuousMap.ext fun t => Subtype.ext (he t)

def pick (x : singular n _⦋m⦌) := (surj x).choose
theorem pick_down (x : singular n _⦋m⦌) : (pick x).down = x := (surj x).choose_spec

def reference (p : Space n) : Vec n := p.property.choose
theorem ref_spec (p : Space n) : reference p ≠ 0 ∧ proj (reference p) = p.val :=
  p.property.choose_spec

def coord (s : Lift n m) (t : Body m) := ratio (s.v t) (reference (s.point t))

theorem coord_ne (s : Lift n m) (t : Body m) : s.coord t ≠ 0 :=
  proj_ratio_ne (s.nz t) (ref_spec (s.point t)).2.symm

theorem coord_smul (s : Lift n m) (t : Body m) :
    s.coord t • reference (s.point t) = s.v t :=
  proj_ratio (s.nz t) (ref_spec (s.point t)).2.symm

theorem coord_scale (s : Lift n m) (w : Lift n k) (t : Body m) (u : Body k)
    (r : ℂ) (hr : s.v t = r • w.v u) : s.coord t = r * w.coord u := by
  have hn : r ≠ 0 := by intro h; exact s.nz t (by rw [hr,h,zero_smul])
  have he : s.point t = w.point u := by
    apply Subtype.ext
    change proj _ = proj _
    rw [hr, proj_scale hn]
  unfold coord ratio
  rw [he,hr,inner_smul_right]
  ring

def start : Body 1 := StdSimplex.single 0
def finish : Body 1 := StdSimplex.single 1

/-- Two continuous square roots on the interval can only differ by
a constant sign, which disappears in the endpoint ratio. -/
theorem square_unique {f g : Body 1 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ t, f t ≠ 0) (h : ∀ t, f t ^ 2 = g t ^ 2) :
    f finish / f start = g finish / g start := by
  have H (t) := sq_eq_sq_iff_eq_or_eq_neg.mp (h t)
  have he : {t | f t = g t}ᶜ = {t | f t = -g t} := by
    ext t
    change f t ≠ g t ↔ f t = -g t
    refine ⟨(H t).resolve_left, ?_⟩
    intro ht h'
    have hz : (2:ℂ) * f t = 0 := by rw [two_mul,h',← neg_eq_iff_add_eq_zero]; exact
      (h'.symm.trans ht).symm
    exact hn t ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have hc : IsClopen {t | f t = g t} :=
    ⟨isClosed_eq hf hg, isClosed_compl_iff.mp (by rw [he]; exact isClosed_eq hf hg.neg)⟩
  have := contract 1
  rcases isClopen_iff.mp hc with heq | heq
  · have he' (t) : f t = -g t :=
      (H t).resolve_left fun h' => (show t ∈ {t | f t = g t} from h') |> fun h'' => by
        rw [heq] at h''; exact h''
    rw [he', he', neg_div_neg_eq]
  · have he' (t) : f t = g t := by
      change t ∈ {t | f t = g t}
      rw [heq]
      exact Set.mem_univ _
    rw [he', he']

end Lift

end
end CapVolume.Projective
