module
public import Proofs.MixedBound
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

/-- Infimum of the one-step ratio separately for each factor. -/
theorem restrict_mixed {L : ℝ} (h : Super (marked P) L) :
    ∃ r : Fin m → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ i, r i) ≤ L ∧
      ∀ i (a : ℝ), (∀ f : (P i).G → ℝ, (∀ g, 0 < f g) →
        (∀ g, adj (P i).S f g ≤ (L - (∑ j, r j) + r i) * f g) →
          a * f 1 ≤ adj (P i).S f 1) → a ≤ r i := by
  obtain ⟨f,hp,hf⟩ := h
  let A (g : Mixed P) (i : Fin m) := ∑ j, f (g * inc P i ((P i).S j))
  let T (i : Fin m) := range fun g => A g i / f g
  have hn (i : Fin m) : (0:ℝ) ∈ lowerBounds (T i) := by
    rintro _ ⟨g,rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun _ _ => (hp _).le) (hp _).le
  let r (i : Fin m) := sInf (T i)
  have lb (g : Mixed P) (i : Fin m) : r i * f g ≤ A g i :=
    (le_div_iff₀ (hp g)).mp (csInf_le ⟨0,hn i⟩ (mem_range_self g))
  have top (g : Mixed P) : ∑ i, A g i ≤ L * f g := by
    simpa only [adj,Fintype.sum_sigma,marked,A] using hf g
  refine ⟨r,fun i => le_csInf (range_nonempty _) (hn i),?_,?_⟩
  · apply le_of_mul_le_mul_right _ (hp 1)
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun i _ => lb 1 i)).trans (top 1)
  intro i a ha
  apply le_csInf (range_nonempty _)
  rintro _ ⟨g,rfl⟩
  rw [le_div_iff₀ (hp _)]
  have ub (x : Mixed P) : A x i ≤ (L - (∑ j, r j) + r i) * f x := by
    have hh := Finset.single_le_sum (f := fun j => A x j - r j*f x)
      (fun j (_ : j ∈ Finset.univ) => sub_nonneg.mpr (lb x j)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib,← Finset.sum_mul] at hh
    linarith [top x]
  have aux := ha (fun y => f (g * inc P i y)) (fun _ => hp _) (fun y => by
    simpa only [A,adj,map_mul,mul_assoc] using ub (g * inc P i y))
  simpa only [A,adj,one_mul,map_one,mul_one] using aux

theorem Response.nonneg {G I : Type} [Group G] [Fintype I] {S : I → G} {w r : ℝ}
    (h : Response S w r) : 0 ≤ r := by
  obtain ⟨f,h1,hp,_,hf⟩ := h
  have hh : 0 ≤ adj S f 1 := Finset.sum_nonneg (fun _ _ => (hp _).le)
  rw [hf,h1,mass,ite_eq_left rfl] at hh
  linarith

theorem block_ratio {q r : ℝ} (P : Block d b) (hb : 1 ≤ b) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (ha : ∀ a : ℝ, (∀ f : P.G → ℝ, (∀ g, 0 < f g) →
      (∀ g, adj P.S f g ≤ (q+r) * f g) → a * f 1 ≤ adj P.S f 1) → a ≤ r) :
    (P.deg : ℝ) ≤ (q+b) * r := by
  rcases le_total b r with h|h
  · have := P.bound
    unfold Block.deg
    nlinarith
  have hp : 0 < q+b := by linarith
  rw [mul_comm,← div_le_iff₀ hp]
  apply ha
  intro f pf hf
  have aux (i : P.I) : f 1 ≤ (q+b) * f (P.S i) := by
    obtain ⟨j,hj⟩ := P.marks.rev i
    have hh := Finset.single_le_sum (f := fun j => f (P.S i * P.S j))
      (fun _ (_ : _ ∈ Finset.univ) => (pf _).le) (Finset.mem_univ j)
    rw [hj] at hh
    exact hh.trans ((hf _).trans (mul_le_mul_of_nonneg_right (by linarith) (pf _).le))
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm _ (q+b)]
  simpa [Block.deg,adj,Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => aux i)

/-- The condition on b makes the root deficit large compared with every
single degree. No lower bound on the number of degree-one factors is needed. -/
theorem mixed_lower {L : ℝ} (hb : 1 ≤ b) (hd : 20*b ≤ √d)
    (e : ∑ i, ((P i).deg : ℝ) = d) (h : Super (marked P) L) (hl : L ≤ 4 * √d) :
    ∃ w ∈ Window d, w⁻¹ + ∑ i, (P i).cost w ≤ L := by
  obtain ⟨r,hr,hrm,ha⟩ := restrict_mixed h
  let q := L - (∑ i, r i)
  have hq : 0 ≤ q := sub_nonneg.mpr hrm
  have hs : q ≤ L := sub_le_self _ (Finset.sum_nonneg fun i _ => hr i)
  have eq : d ≤ (q+b) * (4 * √d) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      block_ratio (P i) hb hq (hr i) (ha i))
    rw [e,← Finset.mul_sum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hrm.trans hl) (by linarith))
  have dp : 0 < √d := by linarith
  have hq' : √d / 10 ≤ q := by
    apply le_of_mul_le_mul_right _ dp
    nlinarith [Real.sq_sqrt (Real.sqrt_pos.mp dp).le]
  have qp : 0 < q := by linarith
  have hw : q⁻¹ ∈ Window d := by
    rw [← one_div]
    exact ⟨by rw [div_le_div_iff₀ (by positivity) qp];linarith,
      by rw [div_le_div_iff₀ qp dp];linarith⟩
  refine ⟨_,hw,?_⟩
  have lo (i : Fin m) : (P i).cost q⁻¹ ≤ r i := by
    by_contra! hlt
    have hr' := (P i).responds _ hw
    apply hlt.not_ge
    apply ha
    intro f pf hf
    exact hr'.compare (by rw [inv_inv]; linarith [(P i).bound,hr'.nonneg])
      (by rw [inv_inv];unfold q at *;linarith) f pf hf
  rw [inv_inv]
  unfold q
  linarith [Finset.sum_le_sum (s := Finset.univ) (fun i _ => lo i)]

end
end SpectralRadii.Walk
