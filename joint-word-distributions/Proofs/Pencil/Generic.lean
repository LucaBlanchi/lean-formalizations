module
public import Proofs.Pencil.Nets
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K : Type} [Field K] {r : ℕ}

variable {b c : Family K r}

theorem clean.small (hb : clean b) (l : Three K) (hl : l ≠ 0) : Small (b l) :=
  by_contra fun h => hb.1 ⟨l,hl,h⟩

theorem clean.thin (hb : clean b) : Thin b :=
  fun l hl => (hb.small l hl).ray_eq

theorem clean.full (hb : clean b) (hr : 1 ≤ r) : Full b := by
  intro l he
  by_contra hn
  obtain ⟨g,hg⟩ := hb.small l hn
  have hj : Function.Injective g := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (fun x => hg x ((rad_iff _ _).mpr (he x))))
  have h := LinearMap.finrank_le_finrank_of_injective hj
  rw [space_dim,finrank_self] at h
  omega

theorem clean.reg (hb : clean b) (n : Normal K) (hn : n ≠ 0) :
    Regular (restriction (plane n hn) b) := by
  by_contra h
  refine hb.2 ⟨n,hn,h,?_⟩
  rintro ⟨t,ht⟩
  apply ht
  have hu := hb.small _ (axis_ne (plane n hn) t)
  rw [map_add,map_smul] at hu
  exact hu

theorem clean.nondeg (hb : clean b) (hr : 1 ≤ r) : Nondeg b := by
  intro x hx
  obtain ⟨_,_,_,n,hn,_⟩ := onPlane (0 : Three K) 0
  exact (hb.reg n hn).joint hr x (hx _) (hx _)

theorem clean.aligned (hb : clean b) (hc : clean c) : Aligned b c := by
  intro x y
  obtain ⟨S,hx,hy,n,hn,rfl⟩ := onPlane x y
  obtain ⟨T,ht,hu⟩ := same_pair (hb.reg n hn) (hc.reg n hn)
  have he (z : Three K) (hz : z ∈ (plane n hn).val) : iso (b z) (c z) T := by
    obtain ⟨a,d,rfl⟩ := span_plane hz
    intro v w
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul]
    exact congrArg₂ (· + ·) (congrArg (a * ·) (ht v w)) (congrArg (d * ·) (hu v w))
  exact ⟨T,he x hx,he y hy⟩

scoped instance finiteNormal [Finite K] : Finite (Normal K) := Module.finite_of_finite K

theorem clean.matches [Finite K] (hb : clean b) (hc : clean c) :
    ∃ e : Box b ≃ Box c, SamePairs e := by
  have hh := hb.aligned hc
  obtain ⟨f,hf⟩ := matched hb.thin hc.thin hh
  exact ⟨_,match_pairs hh hf⟩

theorem clean_count [Finite K] (hr : 1 ≤ r) (hq : 4 ≤ Nat.card K) :
    (Nat.card K - (2*r+13)) * Nat.card (Family K r) ≤
      num (clean (K := K) (r := r)) * (Nat.card K-1) := by
  let L (b : Family K r) := ∃ l, badLine l b
  let P (b : Family K r) := ∃ n, badPlane n b
  have hc : Nat.card (Family K r) ≤ num L + num P + num (clean (K := K) (r := r)) := by
    have hu := num_all L
    have hv := num_split (fun b => ¬L b) P
    have hm : num (fun b => ¬L b ∧ P b) ≤ num P := num_mono (fun _ h => h.2)
    change num (fun b => ¬L b ∧ P b) + num (clean (K := K) (r := r)) = _ at hv
    omega
  by_cases hg : Nat.card K ≤ 2*r+13
  · rw [Nat.sub_eq_zero_of_le hg,zero_mul]; exact Nat.zero_le _
  have hx : Nat.card K-1 = Nat.card K-(2*r+13) + 4 + (2*r-2+10) := by omega
  have h := Nat.mul_le_mul_left (Nat.card K-1) hc
  have ha := line_bound hr hq
  have hd := plane_bound hr hq
  rw [hx] at h ha hd ⊢
  unfold L P at h
  nlinarith only [h,ha,hd]

end WordTests.Pencil
