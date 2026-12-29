module
public import Proofs.FreeTop
public import Proofs.Interval
@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

open Real

/-- At each vertex restrict the supersolution to a translate of each factor.
The infimum of all normalized one-step averages is a single scalar r. -/
theorem restrict_free {m : ℕ} [NeZero m] {L : ℝ} (h : Super (copies m S) L) :
    ∃ r : ℝ, 0 ≤ r ∧ (m:ℝ)*r ≤ L ∧
      ∀ a : ℝ, (∀ f : G → ℝ, (∀ g, 0 < f g) →
        (∀ g, adj S f g ≤ (L - (m-1:ℝ)*r) * f g) → a * f 1 ≤ adj S f 1) → a ≤ r := by
  obtain ⟨f,hp,hf⟩ := h
  let A (g : Free m G) (i : Fin m) := ∑ j, f (g * embed i (S j))
  let T := {a | ∃ g i, a = A g i / f g}
  have ht : T.Nonempty := ⟨_,1,0,rfl⟩
  have hn : (0:ℝ) ∈ lowerBounds T := by
    rintro _ ⟨g,i,rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun _ _ => (hp _).le) (hp _).le
  let r := sInf T
  have lb (g : Free m G) (i : Fin m) : r * f g ≤ A g i :=
    (le_div_iff₀ (hp g)).mp (csInf_le ⟨0,hn⟩ (show A g i / f g ∈ T from ⟨g,i,rfl⟩))
  have top (g : Free m G) : ∑ i, A g i ≤ L * f g := by
    simpa only [adj,Fintype.sum_prod_type,copies,A] using hf g
  refine ⟨r,le_csInf ht hn,?_,?_⟩
  · have hh := (Finset.sum_le_sum (s := Finset.univ) fun i _ => lb 1 i).trans (top 1)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    exact le_of_mul_le_mul_right (by rw [mul_assoc];exact hh) (hp 1)
  intro a ha
  apply le_csInf ht
  rintro _ ⟨g,i,rfl⟩
  rw [le_div_iff₀ (hp _)]
  have ub (x : Free m G) : A x i ≤ (L - (m-1:ℝ)*r) * f x := by
    have hh := Finset.single_le_sum (f := fun j => A x j - r*f x)
      (fun j (_ : j ∈ Finset.univ) => sub_nonneg.mpr (lb x j)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    linarith [top x]
  have aux := ha (fun y => f (g * embed i y)) (fun _ => hp _) (fun y => by
    simpa only [A,adj,map_mul,mul_assoc] using ub (g * embed i y))
  simpa only [A,adj,one_mul,map_one,mul_one] using aux

theorem nbrs (h : Mark S) {b : ℝ} (f : G → ℝ) (hp : ∀ g, 0 < f g)
    (hf : ∀ g, adj S f g ≤ b * f g) :
    (Fintype.card I : ℝ) * f 1 ≤ b * adj S f 1 := by
  have aux (i : I) : f 1 ≤ b * f (S i) := by
    apply le_trans _ (hf (S i))
    have hh := Finset.single_le_sum (f := fun j => f (S i * S j))
      (fun j (_ : j ∈ Finset.univ) => (hp _).le) (Finset.mem_univ i)
    rwa [h.square] at hh
  simpa [adj,Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => aux i)

theorem localize {m : ℕ} [NeZero m] {L : ℝ} (hm : Mark S) (hi : Fintype.card I = 65)
    (h : Super (copies m S) L) (hd : 100000000 ≤ (m : ℝ)*65)
    (hl : L ≤ 4 * √((m:ℝ)*65)) :
    ∃ t ∈ Domain ((m:ℝ)*65), 0 < t ∧ 65*t < 1 ∧
      res S t 1 ∈ Window ((m:ℝ)*65) ∧ (m:ℝ)/t - (m-1:ℝ) / res S t 1 ≤ L := by
  obtain ⟨r,hr,hrm,ha⟩ := restrict_free h
  let b := L - (m-1:ℝ)*r
  let D := √((m:ℝ)*65)
  have ds : D^2 = (m:ℝ)*65 := sq_sqrt (by positivity)
  have d0 : 10000 ≤ D := by nlinarith [sqrt_nonneg ((m:ℝ)*65)]
  have dpos : 0 < D := by linarith
  have m1 : 1 ≤ (m:ℝ) := by linarith
  have rb : r ≤ b := by unfold b; linarith
  have b0 : 0 < b := by
    by_contra! h0
    have hr1 : 1 ≤ r := by
      apply ha
      intro f hp hf
      have hh := nbrs hm f hp hf
      rw [hi] at hh
      have hn : 0 ≤ adj S f 1 := Finset.sum_nonneg (fun _ _ => (hp _).le)
      norm_num at hh
      linarith [hp 1,mul_nonpos_of_nonpos_of_nonneg h0 hn]
    linarith
  have r65 : 65/b ≤ r := by
    apply ha
    intro f hp hf
    have hh := nbrs hm f hp hf
    rw [hi] at hh
    norm_num at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ b0,mul_comm _ b]
    exact hh
  have bu : b ≤ 4*D := by
    unfold b
    exact (sub_le_self L (mul_nonneg (sub_nonneg.mpr m1) hr)).trans hl
  have bl : D/5 ≤ b := by
    have hb : (m-1:ℝ)*r ≤ 4*D := by change L ≤ 4*D at hl; unfold b at b0; linarith
    have hh : (m-1:ℝ)*65 ≤ 4*D*b := (mul_le_mul_of_nonneg_left ((div_le_iff₀ b0).mp r65)
      (sub_nonneg.mpr m1)).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb b0.le)
    apply le_of_mul_le_mul_left _ dpos
    nlinarith
  let t := b⁻¹
  have ht : 0 < t := inv_pos.mpr b0
  have tu : t ≤ 5/D := by rw [show t = 1/b from (one_div b).symm,div_le_div_iff₀ b0 dpos];linarith
  have tl : 1/(4*D) ≤ t := by rw [show t = 1/b from (one_div b).symm]; gcongr
  have sm : 65*t < 1 := by have := (le_div_iff₀ dpos).mp tu; nlinarith
  have card : Bound S 65 := ⟨by norm_num,fun n => by simpa [hi] using steps_bound S n 1⟩
  have hp := res_pos hm card ht sm 1
  have eq : t⁻¹ = b := inv_inv b
  have hrr : b - 1/res S t 1 ≤ r := by
    apply ha
    intro f pf hf
    have e := deficit hm card ht sm f pf (by rw [eq]; exact hf)
    rw [eq] at e
    rw [sub_mul,sub_le_comm,div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith
  have bounds : t ≤ res S t 1 ∧ res S t 1 ≤ 2*t := by
    have ss := resolvent_sums hm card ht sm 1
    have lo := ss.le_tsum 0 fun n _ => mul_nonneg (nn _ _ _) (pow_nonneg ht.le _)
    simp [mass] at lo
    have hu : 65*t ≤ 1/2 := by have := (le_div_iff₀ dpos).mp tu; nlinarith
    have h2 := ss.tsum_le_tsum (fun n => calc
      _ ≤ 65^n * t^n := mul_le_mul_of_nonneg_right (card.2 n) (pow_nonneg ht.le _)
      _ ≤ (1/2:ℝ)^n := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hu _)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h2
    norm_num at h2
    unfold res
    constructor
    · exact le_mul_of_one_le_right ht.le lo
    · rw [mul_comm 2];exact mul_le_mul_of_nonneg_left h2 ht.le
  have hi' : 2*t ≤ 10/D := by rw [le_div_iff₀ dpos]; linarith [(le_div_iff₀ dpos).mp tu]
  refine ⟨t,⟨le_trans ?_ tl, le_trans (by linarith : t ≤ 2*t) hi'⟩,ht,sm,
    ⟨tl.trans bounds.1,bounds.2.trans hi'⟩,?_⟩
  · change 1/(8*D) ≤ 1/(4*D)
    gcongr; linarith
  · rw [div_eq_mul_inv,eq,div_eq_mul_inv]
    simp only [one_div] at hrr
    have hx := mul_le_mul_of_nonneg_left hrr (sub_nonneg.mpr m1)
    unfold b at *
    linarith

end
end SpectralRadii.Walk
