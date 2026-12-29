module
public import Proofs.Group
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)


theorem u_pow (d : K) (m : ℕ) :
    D.u d ^ (m+1) = up p (D.α ^ (m+1)) + inc p ((↑(m+1) : K)*d*D.α^m) := by
  induction m with
  | zero => simp [u]
  | succ m ih =>
    rw [pow_succ _ (m+1),ih,pow_succ D.α (m+1),map_mul (up p),add_mul,inc_mul,red_u]
    unfold u
    rw [mul_add,mul_inc,red_up,add_assoc,← map_add]
    congr 2
    push_cast; ring

theorem u_card (d : K) : D.u d ^ Fintype.card K = up p D.α := by
  obtain ⟨n,_,h⟩ := FiniteField.card K p
  have hc : (↑(Fintype.card K) : K) = 0 := by
    rw [h,Nat.cast_pow,CharP.cast_eq_zero, zero_pow n.ne_zero]
  have H := D.u_pow d (Fintype.card K - 1)
  rw [Nat.sub_add_cancel Fintype.card_pos,FiniteField.pow_card,hc,zero_mul,zero_mul,map_zero,add_zero] at H
  exact H

theorem b_sep (d : K) {x y : V p K} (h : ∀ z, (D.b d x z).1 = (D.b d y z).1) : x = y := by
  by_contra hn
  have hz (v : V p K) : (D.b d (x-y) v).1 = 0 := by
    have H := h v
    simp only [b,c,Prod.fst_sub] at H ⊢
    rw [Prod.snd_sub,sub_mul,mul_sub,map_sub,map_sub,sub_sub_sub_comm,H,sub_self]
  by_cases h0 : bar p (x-y) = 0
  · obtain ⟨a,ha⟩ := ker_bar h0
    obtain ⟨z,hz'⟩ := D.β_onto (x := a) (fun he => hn (sub_eq_zero.mp
      (ha.trans (he ▸ map_zero _)))) (1,0)
    have H := hz (liftV p z)
    rw [ha,b_small,bar_lift,hz',small_fst] at H
    exact one_ne_zero (α := ZMod p) (inc_inj (H.trans (map_zero _).symm))
  obtain ⟨z,hz'⟩ := D.b_onto d h0 (1,0)
  have H := hz z
  rw [hz'] at H
  have he : (1 : ZMod p) = 0 := by simpa using congrArg (red p) H
  exact one_ne_zero he

theorem b_u (d : K) (x y : V p K) :
    (D.b d (D.u d • x) y).1 = (D.b d x y).2 := by
  simp only [b,c,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [mul_assoc,mul_left_comm y.1]

namespace G
variable {D} {d e : K} (F : D.G d ≃* D.G e)
def raw (x : V p K) : D.G d := ⟨x,0⟩
@[simp] theorem raw_v (v : V p K) : (raw (D := D) (d := d) v).v = v := rfl
@[simp] theorem raw_z (v : V p K) : (raw (D := D) (d := d) v).z = 0 := rfl
theorem map_cen (z : Z p) : (F (cen D d z)).v = 0 := by
  rw [← central_iff,Subgroup.mem_center_iff]
  intro y
  obtain ⟨y,rfl⟩ := F.surjective y
  rw [← map_mul,← map_mul]
  exact congrArg F (Subgroup.mem_center_iff.mp ((central_iff _).mpr rfl) _)

theorem vF (x : D.G d) : (F (raw x.v)).v = (F x).v := by
  have he : x = raw x.v * cen D d x.z := by ext1 <;> simp
  exact (show (F x).v = (F (raw x.v)).v from calc
    _ = (F (raw x.v * cen D d x.z)).v := congrArg (fun y => (F y).v) he
    _ = _ := by rw [map_mul,mul_v,map_cen,add_zero]).symm

def induced : V p K →+ V p K where
  toFun x := (F (raw x)).v
  map_zero' := by change (F 1).v = _; simp
  map_add' x y := by
    exact (vF F (raw x * raw y)).trans (by rw [map_mul,mul_v])

theorem ind_surj : Function.Surjective (induced F) := by
  intro v
  obtain ⟨x,hx⟩ := F.surjective (raw v)
  exact ⟨x.v, (vF F x).trans (by rw [hx,raw_v])⟩

theorem ind_b (h : ∀ z, F (cen D d z) = cen D e z) (x y : V p K) :
    D.b e (induced F x) (induced F y) = D.b d x y := by
  have H := congrArg F (comm (raw x) (raw y))
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,comm,h] at H
  exact congrArg G.z H

theorem ind_u (h : ∀ z, F (cen D d z) = cen D e z) (x : V p K) :
    induced F (D.u d • x) = D.u e • induced F x := by
  apply D.b_sep e
  intro z
  obtain ⟨y,rfl⟩ := ind_surj F z
  rw [ind_b F h,b_u,b_u,ind_b F h]

theorem ind_up (h : ∀ z, F (cen D d z) = cen D e z) (x : V p K) :
    induced F (up p D.α • x) = up p D.α • induced F x := by
  have H (n : ℕ) : induced F (D.u d ^ n • x) = D.u e ^ n • induced F x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',mul_smul,mul_smul,ind_u F h,ih]
  simpa only [u_card] using H (Fintype.card K)


def scaled (x : V p K) : K →+ V p K :=
  ⟨⟨fun a => inc p a • x,by simp⟩,by intros; simp [add_smul]⟩

theorem ind_inc (h : ∀ z, F (cen D d z) = cen D e z) (x : V p K) (a : K) :
    induced F (inc p a • x) = inc p a • induced F x := by
  let L := ((induced F).comp (scaled x))
  let L' := (scaled (induced F x))
  have H (m : ℕ) : induced F (inc p (D.α ^ m) • x) = inc p (D.α ^ m) • induced F x := by
    induction m with
    | zero =>
      rw [pow_zero,show inc p (1 : K) = p • 1 by rw [← red_up (p := p) (1 : K),inc_red,map_one],
        smul_assoc,one_smul,map_nsmul,smul_assoc,one_smul]
    | succ m ih =>
      rw [pow_succ',show inc p (D.α * D.α^m) = up p D.α * inc p (D.α^m) by
        rw [mul_inc,red_up],mul_smul,mul_smul,ind_up F h,ih]
  have ha : a = ∑ i, (D.B.basis.repr a i).val • D.B.basis i := by
    conv_lhs => rw [← D.B.basis.sum_repr a]
    exact Finset.sum_congr rfl fun i _ => by rw [← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_zmod_val]
  change L a = L' a
  rw [ha,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_nsmul,map_nsmul,D.B.basis_eq_pow]
    exact congrArg (_ • ·) (show L (D.B.gen ^ i.val) = L' (D.B.gen ^ i.val) from H _)

theorem same (h : ∀ z, F (cen D d z) = cen D e z) : d = e := by
  obtain ⟨x,hx⟩ := ind_surj F (1,0)
  have he := ind_u F h x
  rw [u,u,add_smul,add_smul,map_add,ind_up F h,ind_inc F h,hx] at he
  have ht := congrArg Prod.fst (add_left_cancel he)
  exact inc_inj (p := p) (by simpa using ht : inc p d = inc p e)

