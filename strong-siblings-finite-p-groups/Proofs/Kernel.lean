module
public import Proofs.Move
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

abbrev low (D : Data p K) (d : K) (z : ZMod p × ZMod p) := cen D d (small p z)

theorem low_mem {N : Subgroup (D.G d)} [N.Normal] {x : D.G d} (hx : x ∈ N)
    (hv : x.v ≠ 0) (z : ZMod p × ZMod p) : low D d z ∈ N := by
  obtain ⟨y,hy⟩ := b_nonzero hv z
  unfold low
  rw [← hy,mul_assoc (x*y),mul_assoc x,← mul_assoc y]
  exact N.mul_mem hx (Subgroup.Normal.conj_mem (show N.Normal from inferInstance) _ (N.inv_mem hx) y)

theorem low_inter {N : Subgroup (D.G d)} [N.Normal] (hne : N ≠ ⊥) :
    ∃ w ≠ (0 : ZMod p × ZMod p), low D d w ∈ N := by
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ N, x ≠ 1 := by
    by_contra! h
    exact hne (bot_unique fun x hx => h x hx)
  by_cases hv : x.v = 0
  · have H : cen D d x.z = x := G.ext hv.symm rfl
    by_cases hz : bar p x.z = 0
    · obtain ⟨t,ht⟩ := ker_bar hz
      have ht' : low D d t = x := (congrArg (cen D d) ht.symm).trans H
      exact ⟨t,fun he => hx' (by rw [← ht',he,low,map_zero,cen_zero]),ht'.symm ▸ hx⟩
    refine ⟨bar p x.z,hz,?_⟩
    have hc (n : ℕ) : cen D d (n • x.z) = x ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [add_smul,one_smul,cen_add,ih,H,pow_succ]
    rw [low,small_bar,hc]; exact N.pow_mem hx p
  obtain ⟨w,hw⟩ := exists_ne (0 : ZMod p × ZMod p)
  exact ⟨w,hw,low_mem hx hv _⟩

theorem err_low (d e : K) (S : EndK p K) (x y : K × K) :
    ∃ z, D.err d e S x y = small p z :=
  ⟨_,rfl⟩

theorem fix_line (D : Data p K) (d e : K) {w : ZMod p × ZMod p} (hw : w ≠ 0) :
    ∃ S : EndK p K, ∀ x y, ∃ a : ZMod p, D.err d e S x y = small p (a • w) := by
  let i := algebraMap (ZMod p) K
  have hn : i w.2 - D.α * i w.1 ≠ 0 := by
    intro he
    have h : i w.2 + i (-w.1) * D.α = 0 := by
      rw [show i (-w.1) = -i w.1 from map_neg (algebraMap (ZMod p) K) _,neg_mul,mul_comm (i w.1),← sub_eq_add_neg]; exact he
    obtain ⟨h2,h1⟩ := D.not_base _ _ h
    exact hw (Prod.ext (neg_eq_zero.mp h1) h2)
  let r := (e-d)/(i w.2-D.α*i w.1)
  have he : e-d = r * (i w.2 - D.α * i w.1) := (div_mul_cancel₀ _ hn).symm
  refine ⟨planeMap p 0 0 0 (i w.1*r),fun x y => ⟨D.f (r*(x.1*y.2)),?_⟩⟩
  apply congrArg (small p)
  change (D.f ((0*x.1+0*x.2)*y.2+x.1*(0*y.1+i w.1*r*y.2)),
    D.f (D.α*((0*x.1+0*x.2)*y.2+x.1*(0*y.1+i w.1*r*y.2))+(e-d)*(x.1*y.2))) = _
  rw [he]
  apply Prod.ext
  · change D.f _ = _ * w.1
    rw [mul_comm _ w.1, show w.1 * D.f (r*(x.1*y.2)) = D.f (w.1 • (r*(x.1*y.2))) from (map_smul D.f w.1 _).symm,Algebra.smul_def]
    congr 1; dsimp [i]; ring
  · change D.f _ = _ * w.2
    rw [mul_comm _ w.2, show w.2 * D.f (r*(x.1*y.2)) = D.f (w.2 • (r*(x.1*y.2))) from (map_smul D.f w.2 _).symm,Algebra.smul_def]
    congr 1; dsimp [i]; ring

theorem line_mem {N : Subgroup (D.G d)} {w : ZMod p × ZMod p} (hw : low D d w ∈ N)
    (a : ZMod p) : low D d (a • w) ∈ N := by
  have H (n : ℕ) : low D d (n • w) ∈ N := by
    induction n with
    | zero => simp [low]
    | succ n ih =>
      rw [add_smul,one_smul,low,map_add,cen_add]
      exact N.mul_mem ih hw
  simpa only [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] using H a.val

