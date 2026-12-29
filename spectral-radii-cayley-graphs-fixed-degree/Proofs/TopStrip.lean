module
public import Proofs.RealizeMode
public import Proofs.AngleGap
public import Proofs.BandSum
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

open Rotor
open scoped Real

theorem upper_band : ∃ (D : ℕ) (x : ℝ), x < D ∧ Icc x (D:ℝ) ⊆ symY D := by
  obtain ⟨R,u,v,hR,hu,huv,hh⟩ := eventual_band
  obtain ⟨m,hm⟩ := exists_nat_gt (32/(v-u))
  have p := sub_pos.mpr huv
  have pm : 0 < m := by exact_mod_cast (show (0:ℝ) < m from (by positivity : 0 < 32/(v-u)).trans hm)
  have hw := bands_meet hu huv (sq_nonneg (R:ℝ)) ((div_lt_iff₀ p).mp hm).le
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hh.and hw)
  let a := fun n => (R:ℝ)^2*height n u
  let b := fun n => (R:ℝ)^2*height n v
  have ht : Tendsto a atTop (nhds ((↑(2*R^2 : ℕ)):ℝ)) := by
    have hc : Tendsto (fun n : ℕ => 2*((n:ℝ)+2+u)) atTop atTop :=
      tendsto_atTop.2 fun z => by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max 0 z))]
          with n hn
        linarith [(le_max_right _ _).trans hn]
    have h : Tendsto (fun n : ℕ => angle n u) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hc
    simpa [a,height,mul_comm,Function.comp_def] using (((Real.continuous_cos.tendsto _).comp (h.const_mul 2)).const_mul 2).const_mul ((R:ℝ)^2)
  refine ⟨m*(2*R^2),m*a N,?_,fill_limit (N := N) pm a b ht
    (fun n hn => (hN n hn).1) (fun n hn => (hN n hn).2)⟩
  have hp : 0 < angle N u := by unfold angle;positivity
  have hl : 2*angle N u ≤ π := by
    nlinarith [angle_eq hu N,Real.pi_pos,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hp.le]
  have lt := cos_lt_cos_of_nonneg_of_le_pi le_rfl hl (by positivity)
  rw [cos_zero] at lt
  push_cast
  unfold a height
  rw [mul_left_comm ((R:ℝ)^2),← mul_one (2*(R:ℝ)^2)]
  nlinarith [mul_pos (show 0 < (m:ℝ)*(R:ℝ)^2 by positivity) (sub_pos.mpr lt)]

theorem top_strip (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ Icc (1-C/k) 1, symDegree k x := by
  obtain ⟨D,a,hA,h⟩ := upper_band
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (C/(D-a)))
  have pm : 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  have hC := (div_lt_iff₀ (sub_pos.mpr hA)).mp ((le_max_right _ _).trans_lt hm)
  filter_upwards [eventually_ge_atTop (m*D),eventually_ge_atTop 2] with k hk hk'
  rintro x ⟨lo,up⟩
  rcases up.eq_or_lt with rfl|hx
  · exact (ones k hk').sym
  have pk : 0 < (k:ℝ) := by have : 0 < k := by omega
                            positivity
  let y := (x*k - ↑(k-m*D))/m
  have hy : y ∈ Icc a D := by
    unfold y
    rw [Nat.cast_sub hk,Nat.cast_mul]
    constructor
    · rw [le_div_iff₀ pm]
      have h := (le_div_iff₀ pk).mp (show 1-x ≤ C/k by linarith)
      linarith
    · rw [div_le_iff₀ pm]
      nlinarith
  have he := add_symY _ _ _ _ (times_symY (h hy) m) (unit_symY (k-m*D))
  rw [Nat.add_sub_of_le hk,show (m:ℝ)*y + ↑(k-m*D) = x*k by
    unfold y;rw [mul_div_cancel₀ _ pm.ne'];ring] at he
  obtain ⟨G,I,_,_,S,hi,hs,ht,hr⟩ := he
  have htop := sym_real hs (x := x*k) (by rw [hi];nlinarith) ht
  rwa [hi,mul_div_cancel_right₀ _ pk.ne'] at htop

end
end SpectralRadii.Walk
