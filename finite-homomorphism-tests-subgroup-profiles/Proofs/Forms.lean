module

public import Proofs.Transport

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

variable {W V : Submodule (ZMod p) K}
open G

def form (C : Frame p K) (a : K) (u x : C.V) (k : ℕ) := inc C a u * pivot C a x ^ k

@[simp] lemma form_t (u x : C.V) (k : ℕ) : (form C a u x k).t = (k : ZMod p) := by
  simp [form,nsmul_eq_mul]

lemma form_v (u x : C.V) (k : ℕ) : (form C a u x k).v = u + (pivot C a x ^ k).v := by
  simp [form]

lemma pivot_v (C : Frame p K) (a : K) (x : C.V) (k : ℕ) :
    (pivot C a x ^ k).v = k • x + k.choose 2 • C.soc (a*C.top x) := by
  rw [v_pow,v_pivot,t_pivot,one_smul]

lemma form_top (u x : C.V) (k : ℕ) :
    C.top (form C a u x k).v = C.top u + (k : ZMod p) • C.top x := by
  rw [form_v,pivot_v,map_add,map_add,map_nsmul,map_nsmul,C.ts,smul_zero,add_zero,
    Nat.cast_smul_eq_nsmul]

lemma form_p (u x : C.V) (k : ℕ) :
    form C a u x (p+k) = form C a (u + C.soc (powerMap p a (C.top x))) x k := by
  rw [form,pow_add,pivot_pow,← mul_assoc,z,inc_mul]; rfl

lemma form_mul (u v x : C.V) (k l : ℕ) :
    form C a u x k * form C a v x l =
      form C a (u + (v + C.soc ((k : ZMod p) • (a * C.top v)))) x (k+l) := by
  have he := mul_inv_eq_iff_eq_mul.mp (conj_inc (pivot C a x ^ k) v)
  rw [t_pow,t_pivot,nsmul_eq_mul,mul_one] at he
  rw [form,form,form,← mul_assoc,mul_assoc (inc C a u),he,← mul_assoc,
    inc_mul,mul_assoc,← pow_add]

lemma form_exists (y : G C a) (hy : y.t ≠ 0) :
    ∃ (u x : C.V) (k : ℕ), C.top u = 0 ∧ y = form C a u x k := by
  obtain ⟨x,hx⟩ := C.onto (y.t⁻¹ • C.top y.v)
  let k := y.t.val
  let u := y.v - (pivot C a x ^ k).v
  have e : y = form C a u x k := G.ext
    (by rw [form_v]; unfold u; rw [sub_add_cancel])
    (by rw [form_t]; exact (ZMod.natCast_zmod_val _).symm)
  refine ⟨u,x,k,?_,e⟩
  have h := congrArg (fun z => C.top z.v) e
  change C.top y.v = C.top (form C a u x k).v at h
  rw [form_top,hx,show (k : ZMod p) = y.t from ZMod.natCast_zmod_val _,
    smul_inv_smul₀ hy] at h
  exact add_right_cancel ((h.symm).trans (zero_add _).symm)

namespace Transport
variable (d : Transport C a b W V)

def symm : Transport C b a V W where
  S := d.S.symm
  mem x := by simpa only [d.S.apply_symm_apply] using (d.mem (d.S.symm x)).symm
  intertwine y hy := by
    obtain ⟨x,rfl⟩ := d.S.surjective y
    rw [d.S.symm_apply_apply,← d.intertwine _ ((d.mem x).mpr hy),d.S.symm_apply_apply]
  t := d.t.symm
  top x := by
    obtain ⟨x,rfl⟩ := d.t.surjective x
    rw [d.t.symm_apply_apply,d.top,d.S.symm_apply_apply]
  soc x := by
    obtain ⟨x,rfl⟩ := d.S.surjective x
    rw [d.S.symm_apply_apply,← d.soc,d.t.symm_apply_apply]
  T := d.T.symm
  delta x y h := by
    let u := d.T.symm y
    let v := d.t.symm (x-y) + u
    have e : v-u = d.t.symm (x-y) := add_sub_cancel_right _ _
    have hv : C.top v - C.top u ∈ W := by
      rw [← map_sub,e,d.mem,← d.top,d.t.apply_symm_apply,map_sub]
      exact h
    have hh := d.delta v u hv
    rw [e,d.t.apply_symm_apply,show d.T u = y from d.T.apply_symm_apply _] at hh
    have hx : d.T.symm x = v := d.T.symm_apply_eq.mpr (sub_left_inj.mp hh).symm
    rw [hx]
    exact e
  pow x := by
    obtain ⟨x,rfl⟩ := d.T.surjective x
    rw [d.T.symm_apply_apply,d.pow,d.S.symm_apply_apply]

lemma pow_diff (x y : C.V) (h : C.top x - C.top y ∈ W) (k : ℕ) :
    (pivot C b (d.T x) ^ k).v - (pivot C b (d.T y) ^ k).v =
      d.t ((pivot C a x ^ k).v - (pivot C a y ^ k).v) := by
  have he : b * C.top (d.T x) - b * C.top (d.T y) =
      d.S (a*C.top x - a*C.top y) := by
    rw [← mul_sub,← map_sub,d.delta _ _ h,d.top,map_sub,← mul_sub,d.intertwine _ h]
  rw [pivot_v,pivot_v,pivot_v,pivot_v,add_sub_add_comm,add_sub_add_comm (k • x),
    ← smul_sub,← smul_sub,← smul_sub,← smul_sub,← map_sub C.soc,← map_sub C.soc,d.delta _ _ h,he,
    map_add,map_nsmul,map_nsmul,d.soc]

def base (C : Frame p K) (z : K) := (C.onto z).choose

lemma top_base (C : Frame p K) (z : K) : C.top (base C z) = z := (C.onto z).choose_spec

def send (y : G C a) : G C b :=
  let v := base C (y.t⁻¹ • C.top y.v)
  form C b (d.t (y.v - (pivot C a v ^ y.t.val).v)) (d.T v) y.t.val

lemma send_inc (x : C.V) : d.send (inc C a x) = inc C b (d.t x) := by
  simp [send,form]

lemma send_small (u x : C.V) (hu : C.top u ∈ W) (k : ℕ) (hk : k < p) :
    d.send (form C a u x k) = form C b (d.t u) (d.T x) k := by
  by_cases hk0 : k = 0
  · subst k
    simp [form,d.send_inc]
  let v := base C ((k : ZMod p)⁻¹ • C.top (form C a u x k).v)
  have he : (k : ZMod p) ≠ 0 := fun h =>
    (not_le_of_gt hk) (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0)
      ((ZMod.natCast_eq_zero_iff k p).mp h))
  have hv : C.top x - C.top v ∈ W := by
    unfold v
    rw [top_base,form_top,smul_add,inv_smul_smul₀ he,add_comm _ (C.top x),← sub_sub,sub_self,zero_sub]
    exact W.neg_mem (W.smul_mem _ hu)
  unfold send
  simp only [form_t, ZMod.val_natCast,Nat.mod_eq_of_lt hk]
  change form C b (d.t ((form C a u x k).v - (pivot C a v ^ k).v)) (d.T v) k = _
  apply G.ext
  · rw [form_v,form_v,form_v,add_sub_assoc,map_add,← d.pow_diff _ _ hv]
    abel
  · rw [form_t,form_t]

theorem send_form (u x : C.V) (hu : C.top u ∈ W) (k : ℕ) :
    d.send (form C a u x k) = form C b (d.t u) (d.T x) k := by
  induction k using Nat.strong_induction_on generalizing u with
  | h k ih =>
    by_cases hk : k < p
    · exact d.send_small _ _ hu k hk
    have hp : 0 < p := (Fact.out (p := Nat.Prime p)).pos
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hk)
    rw [form_p,form_p,ih l (by omega) _ (by rw [map_add,C.ts,add_zero]; exact hu)]
    rw [map_add,d.soc,d.pow]

lemma send_inv (y : G C a) : d.symm.send (d.send y) = y := by
  by_cases ht : y.t = 0
  · rw [eq_inc ht,d.send_inc,d.symm.send_inc]
    exact congrArg (inc C a) (d.t.symm_apply_apply _)
  obtain ⟨u,x,k,hu,rfl⟩ := form_exists y ht
  rw [d.send_form _ _ (by rw [hu]; exact W.zero_mem),
    d.symm.send_form _ _ (by rw [d.top,hu,map_zero]; exact V.zero_mem)]
  exact congrArg₂ (fun u x => form C a u x k) (d.t.symm_apply_apply u) (d.T.symm_apply_apply x)

def equiv : G C a ≃ G C b where
  toFun := d.send
  invFun := d.symm.send
  left_inv := d.send_inv
  right_inv := d.symm.send_inv

lemma send_z (z : K) : d.send (G.z C a z) = G.z C b (d.S z) := by
  rw [G.z,d.send_inc,d.soc]; rfl

lemma send_t (y : G C a) : (d.send y).t = y.t := by
  unfold send
  rw [form_t,ZMod.natCast_zmod_val]

lemma send_z_mul (z : K) (y : G C a) :
    d.send (G.z C a z * y) = G.z C b (d.S z) * d.send y := by
  by_cases ht : y.t = 0
  · rw [eq_inc ht,G.z,inc_mul,d.send_inc,d.send_inc,map_add,d.soc,G.z,inc_mul]
  obtain ⟨u,x,k,hu,rfl⟩ := form_exists y ht
  have h (a : K) (z : K) (u x : C.V) :
      G.z C a z * form C a u x k = form C a (C.soc z+u) x k := by
    rw [form,G.z,← mul_assoc,inc_mul]; rfl
  rw [h,d.send_form _ _ (by rw [map_add,C.ts,hu,zero_add]; exact W.zero_mem),
    d.send_form _ _ (by rw [hu]; exact W.zero_mem),h,map_add,d.soc]

end Transport
end TwoProfiles.Siblings
