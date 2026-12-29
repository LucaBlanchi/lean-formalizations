module

public import Proofs.Affine

@[expose] public noncomputable section

namespace NonNormalTower

namespace Mapping

variable {A p : ℕ} [hp : Fact p.Prime] (n : ℕ)

omit hp in
lemma translation_order {f : Equiv.Perm (ZMod (p^n))} {b : ZMod (p^n)}
    (h : ∀ y, f y = y+b) : f^(p^n) = 1 := by
  ext y
  have he (k : ℕ) : (f^k) y = y+(k : ZMod (p^n))*b := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,ih,h,Nat.cast_succ,add_mul,one_mul,add_assoc]
  rw [he,ZMod.natCast_self,zero_mul,add_zero]; rfl

lemma affine_order (ha : A ≡ 1 [MOD p]) (hc : p.Coprime A) :
    HasPOrders p (affine n hc) := by
  intro g
  obtain ⟨a,b,ha',h⟩ := affine_shape n ha hc g
  let f := affine n hc g
  have he (k : ℕ) : ∃ c, ∀ y, (f^k) y = a^k*y+c := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨c,hc'⟩ := ih
      refine ⟨a*c+b, fun y => ?_⟩
      rw [pow_succ',Equiv.Perm.mul_apply,hc',h,pow_succ',mul_add,mul_assoc,add_assoc]
  obtain ⟨c,he'⟩ := he (p^n)
  refine ⟨n+n,?_⟩
  rw [pow_add,pow_mul]
  exact translation_order n (b := c) (by simpa [f,ha'] using he')

lemma find_modulus {z : ℤ} (hz : z ≠ 0) (p : ℕ) [h : Fact p.Prime] :
    ∃ n : ℕ, (z : ZMod (p^n)) ≠ 0 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt z.natAbs h.out.one_lt
  refine ⟨n, fun he => ?_⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  have h' : p^n ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr he
  exact hn.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h')

lemma residual (ha : A ≡ 1 [MOD p]) (hc : p.Coprime A) : Residual p (Bg A) := by
  intro g hg
  by_cases he : ht (stable A) g = 0
  · obtain ⟨i,z,hz,rfl⟩ := height_zero he hg
    obtain ⟨n,hn⟩ := find_modulus hz p
    refine ⟨_,kernel_basic (affine_order n ha hc),?_⟩
    intro hg'
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,mul_eq_one_iff_eq_inv,
      inv_mul_eq_iff_eq_mul,mul_inv_cancel] at hg'
    apply hn
    simpa [affine_x,-map_zpow] using DFunLike.congr_fun hg' 0
  · obtain ⟨n,hn⟩ := find_modulus he p
    let f := (translations (p^n)).comp (stable A)
    have ho : HasPOrders p f := by
      intro b
      exact ⟨n,translation_order n (b := (ht (stable A) b : ZMod (p^n))) (fun y => add_comm _ _)⟩
    refine ⟨_,kernel_basic ho,fun hh => hn ?_⟩
    have h := DFunLike.congr_fun (MonoidHom.mem_ker.mp hh) 0
    change (ht (stable A) g : ZMod (p^n)) + 0 = 0 at h
    simpa using h

end Mapping

lemma mag_principal (p : ℕ) (i : Roles p) : magnitude p i ≡ 1 [MOD p] := by
  cases i with
  | none => exact Nat.ModEq.refl _
  | some b =>
    simp only [magnitude,degree]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left
      (dvd_pow_self _ (by unfold depth; split <;> decide)) _)

theorem residual_proof (p : ℕ) [Fact p.Prime] :
    Residual p (GroupAt p) ∧ Function.Injective (embedding p (GroupAt p)) := by
  have h : Residual p (GroupAt p) := residual_free fun i =>
    Mapping.residual (mag_principal p i) (mag_coprime p i)
  exact ⟨h,dense_injective h⟩

end NonNormalTower
