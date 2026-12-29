module
public import Proofs.Clique
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

def Gain (d b : ℝ) (k : ℕ) (g : ℝ → ℝ) :=
  Bundle d b k (fun w => k*rho w + g w) ∧ ContinuousOn g (Window d)

theorem clique_bundle (n : ℕ) (hn : 1 ≤ n) (hb : n ≤ b) (hd : 100000000 ≤ d) (hs : 20*b ≤ √d) :
    ∃ r : ℝ → ℝ, Bundle d b n (fun w => n*r w) ∧ ContinuousOn r (Window d) ∧
      ∀ w ∈ Window d, (n-1:ℝ)*w^2/8 ≤ r w-rho w ∧ r w-rho w ≤ 2*(n-1:ℝ)*w^2 := by
  obtain ⟨r,hc,hr⟩ := clique_param n hn hd (by linarith)
  let Q : Block d b := {
    G := Circle (n+1)
    I := {x : Circle (n+1) // x ≠ 1}
    S := complete
    marks := clique_sym _
    bound := by rw [clique_card];exact hb
    cost := fun w => n * r w
    responds := fun w hw => clique_response n (hr w hw).1 ((hr w hw).2.1.trans
      (by norm_num)) (hr w hw).2.2
  }
  refine ⟨r,(show Bundle d b n Q.cost from (show Q.deg = n from clique_card _) ▸ Bundle.single Q),hc,?_⟩
  intro w hw
  obtain ⟨hp,hu,he⟩ := hr _ hw
  have wp := window_pos (by linarith : 0 < d) hw
  apply clique_bounds (by exact_mod_cast hn) wp (window_small hd hw) _ hp hu he
  nlinarith [(le_div_iff₀ (by positivity : 0 < √d)).mp hw.2,
    mul_le_mul_of_nonneg_left (show 20*n ≤ √d by linarith) wp.le]

theorem free_bundle (n : ℕ) (hb : 1 ≤ b) (hd : 100000000 ≤ d) (hs : 20*b ≤ √d) :
    Bundle d b n (fun w => n*rho w) := by
  obtain ⟨r,h,_,he⟩ := clique_bundle 1 le_rfl (by simpa using hb) hd hs
  have h' := h.times n
  rw [Nat.mul_one] at h'
  apply h'.congr
  intro w hw
  have hh := he _ hw
  norm_num at hh ⊢
  rw [show r w = rho w by linarith [hh.1,hh.2]]
  exact Or.inl rfl

theorem clique_gain (n : ℕ) (hn : 1 ≤ n) (hb : n ≤ b) (hd : 100000000 ≤ d) (hs : 20*b ≤ √d) :
    ∃ g, Gain d b n g ∧ ∀ w ∈ Window d, n*(n-1:ℝ)*w^2/8 ≤ g w ∧ g w ≤ 2*n*(n-1:ℝ)*w^2 := by
  obtain ⟨r,h,hc,he⟩ := clique_bundle n hn hb hd hs
  refine ⟨fun w => n * (r w-rho w),⟨h.congr (by intro w _;ring),
    continuousOn_const.mul (hc.sub (rho_cont (by linarith)))⟩,?_⟩
  intro w hw
  obtain ⟨hl,hu⟩ := he _ hw
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]

theorem cycle_gain (n : ℕ) (hn : 3 ≤ n) (hb : 2 ≤ b) (hd : 100000000 ≤ d) (hs : 20*n ≤ √d) :
    ∃ g, Gain d b 2 g ∧ ∀ w ∈ Window d, w^(n-1)/8 ≤ g w ∧ g w ≤ 2*w^(n-1) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨r,hc,hr⟩ := cycle_param n (by omega) hd
  let Q : Block d b := {
    G := Circle n
    I := Bool
    S := orientation n
    marks := orientation_mark hn
    bound := by simpa using hb
    cost := fun w => (r w)⁻¹ + r w - w⁻¹
    responds := fun w hw => cycle_response hn (hr w hw).1 ((hr w hw).2.1.trans
      (by norm_num)) (hr w hw).2.2
  }
  have dp : 0 < d := by linarith
  have cc : ContinuousOn Q.cost (Window d) :=
    ((hc.inv₀ (fun _ hw => (hr _ hw).1.ne')).add hc).sub
      (continuousOn_id.inv₀ fun _ hw => (window_pos dp hw).ne')
  have h : Bundle d b 2 Q.cost := (show Q.deg = 2 by simp [Q,Block.deg]) ▸ Bundle.single Q
  refine ⟨fun w => Q.cost w - 2*rho w,⟨h.congr (by intro w _;norm_num),
    cc.sub (continuousOn_const.mul (rho_cont dp))⟩,?_⟩
  intro w hw
  obtain ⟨hp,hu,he⟩ := hr _ hw
  have wp := window_pos dp hw
  apply cycle_bounds hn wp (window_small hd hw) _ hp hu he
  nlinarith [(le_div_iff₀ (by positivity : 0 < √d)).mp hw.2, mul_le_mul_of_nonneg_left hs wp.le]

end
end SpectralRadii.Walk
