module
public import Proofs.Quotients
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

theorem conj_cl (x y : D.G d) (h : IsConj x y) :
    IsConj (changeLift D d e x) (changeLift D d e y) := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp h
  by_cases hx : x.π = 0
  · exact isConj_iff.mpr ⟨changeLift D d e a,(cl_conj hx a).symm⟩
  obtain ⟨z,hz⟩ := D.b_onto e hx (D.b d x.v a.v)
  refine isConj_iff.mpr ⟨⟨z,0⟩,?_⟩
  have he : D.b e z x.v = D.b d a.v x.v := by
    simpa [b] using congrArg Neg.neg hz
  rw [conj,conj,cl_mul _ _ (Or.inl (π_cen _)),cl_cen,cl_v]
  exact congrArg (fun w => cen D e w * changeLift D d e x) he

theorem conj_low {x y : D.G d} (h : x.v = y.v) (hx : x.v ≠ 0)
    (hz : bar p x.z = bar p y.z) : IsConj x y := by
  obtain ⟨a,ha⟩ := ker_bar (x := x.z-y.z) (by rw [map_sub,hz]; exact sub_self _)
  obtain ⟨w,hw⟩ := b_nonzero hx a
  rw [comm] at hw
  have he : D.b d w.v x.v = y.z-x.z := by
    have H : D.b d x.v w.v = small p a := congrArg G.z hw
    rw [← ha] at H
    simpa [b] using congrArg Neg.neg H
  exact isConj_iff.mpr ⟨w,by rw [conj,he]; ext1 <;> simp [h]⟩

theorem z_pow (x : D.G d) (n : ℕ) :
    (x^n).z = n • x.z + n.choose 2 • D.c d x.v x.v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H : D.c d (n • x.v) x.v = n • D.c d x.v x.v := by
      apply Prod.ext <;> simp only [c,Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,mul_smul_comm,map_nsmul]
    rw [pow_succ,mul_z,v_pow,H,ih,Nat.choose_succ_succ,Nat.choose_one_right,
      add_smul,add_smul,one_smul]; abel

theorem p_dvd {x : K × K} (hx : x ≠ 0) {n : ℕ} (h : n • x = 0) : p ∣ n := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p)] at h
  exact (ZMod.natCast_eq_zero_iff n p).mp ((smul_eq_zero.mp h).resolve_right hx)

theorem p_choose {x : V p K} (hx : bar p x ≠ 0) {n : ℕ} (h : n • x = 0) :
    p ∣ n.choose 2 := by
  have hd := p_dvd hx (n := n) (by rw [← map_nsmul,h,map_zero])
  obtain ⟨m,hm⟩ := hd
  rw [hm,mul_comm,mul_smul,← small_bar,← map_nsmul] at h
  obtain ⟨k,hk⟩ := p_dvd hx (n := m) (small_inj (h.trans (map_zero _).symm))
  have hd2 : p*p ∣ n := ⟨k,by rw [hm,hk,mul_assoc]⟩
  cases n with
  | zero => simp
  | succ n =>
    have hh := Nat.add_one_mul_choose_eq n 1
    rw [Nat.choose_one_right] at hh
    have hd3 : p*p ∣ (n+1).choose 2 * 2 := hh ▸ dvd_mul_of_dvd_left hd2 _
    have hp : p.Prime := Fact.out
    by_cases h2 : p ∣ 2
    · have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      conv_rhs at hd3 => rhs; rw [← hp2]
      exact Nat.dvd_of_mul_dvd_mul_right hp.pos hd3
    exact (hp.dvd_mul.mp (dvd_trans (dvd_mul_right _ _) hd3)).resolve_right h2

theorem cl_power (x : D.G d) (n : ℕ) :
    IsConj (changeLift D d e (x^n)) ((changeLift D d e x)^n) := by
  by_cases hx : π x = 0
  · suffices he : changeLift D d e (x^n) = (changeLift D d e x)^n by rw [he]
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih => rw [pow_succ,pow_succ,cl_mul _ _ (Or.inr hx),ih]
  have hz : bar p (D.c d x.v x.v) = bar p (D.c e x.v x.v) := by
    apply Prod.ext <;> simp [c]
  by_cases hn : n • x.v = 0
  · suffices he : changeLift D d e (x^n) = (changeLift D d e x)^n by rw [he]
    obtain ⟨k,hk⟩ := p_choose hx hn
    ext1
    · simp [v_pow]
    simp only [cl_z,cl_v,z_pow,hk,mul_comm p k,mul_smul,← small_bar,hz]
  apply conj_low
  · simp [v_pow]
  · simpa [v_pow] using hn
  · simp only [cl_z,z_pow,cl_v,map_add,map_nsmul,hz]

