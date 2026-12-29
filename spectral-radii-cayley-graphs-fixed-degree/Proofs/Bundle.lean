module
public import Proofs.MixedLower
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

/-- Family of blocks with prescribed total degree and response. -/
def Bundle (d b : ℝ) (k : ℕ) (A : ℝ → ℝ) :=
  ∃ (m : ℕ) (P : Fin m → Block d b), (∑ i, (P i).deg) = k ∧
    ∀ w ∈ Window d, (∑ i, (P i).cost w) = A w

namespace Bundle
variable {k l : ℕ} {A B : ℝ → ℝ}

theorem congr (h : Bundle d b k A) (he : ∀ w ∈ Window d, A w = B w) :
    Bundle d b k B := by
  obtain ⟨m,P,hp,h⟩ := h
  exact ⟨m,P,hp,fun w hw => (h w hw).trans (he w hw)⟩

theorem single (Q : Block d b) : Bundle d b Q.deg Q.cost :=
  ⟨1,fun _ => Q,by simp,by simp⟩

theorem add (h : Bundle d b k A) (h' : Bundle d b l B) :
    Bundle d b (k+l) (fun w => A w + B w) := by
  obtain ⟨m,P,hp,h⟩ := h
  obtain ⟨n,Q,hq,h'⟩ := h'
  refine ⟨m+n,Fin.append P Q,?_,?_⟩
  · rw [Fin.sum_univ_add]
    simp [hp,hq]
  intro w hw
  rw [Fin.sum_univ_add]
  simp [h w hw,h' w hw]

theorem times (h : Bundle d b k A) (n : ℕ) :
    Bundle d b (n*k) (fun w => n * A w) := by
  induction n with
  | zero => exact ⟨0,Fin.elim0,by simp,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih.add h).congr (by intro w _; simp [add_mul])

end Bundle

/-- Symmetric markings, without requiring each letter to be an involution. -/
def symDegree (d : ℕ) (x : ℝ) : Prop :=
  ∃ (G I : Type) (_ : Group G) (_ : Fintype I) (S : I → G), Infinite G ∧ Group.ResiduallyFinite G ∧
    Fintype.card I = d ∧ Injective S ∧ (∀ i, S i ≠ 1) ∧ (∀ i, ∃ j, S i * S j = 1) ∧
    Subgroup.closure (range S) = ⊤ ∧
    Tendsto (fun n : ℕ => pReturn S (2*n) ^ (((2*n : ℕ) : ℝ)⁻¹)) atTop (nhds x)

theorem atDegree.sym {k : ℕ} {x : ℝ} (h : atDegree k x) : symDegree k x := by
  obtain ⟨G,I,_,_,S,hi,hr,he,hj,hn,hs,hg,ht⟩ := h
  exact ⟨G,I,_,_,S,hi,hr,he,hj,hn,fun i => ⟨i,by simpa only [hs i] using mul_inv_cancel (S i)⟩,hg,ht⟩

theorem sym_limit {G I : Type} [Group G] [Fintype I] {S : I → G}
    (h : Sym S) {x : ℝ} (nz : 0 < (Fintype.card I : ℝ)) (ht : Top S x) :
    Tendsto (fun n : ℕ => pReturn S (2*n) ^ (((2*n : ℕ) : ℝ)⁻¹)) atTop
      (nhds (x / Fintype.card I)) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by exact_mod_cast nz : 0 < Fintype.card I)
  obtain ⟨j,hj⟩ := h.rev i
  have two : 1 ≤ steps S 2 1 := by
    rw [steps_succ,adj]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => steps S 1 (1*S i))
      (fun a _ => nn _ _ _) (Finset.mem_univ i))
    rw [one_mul,steps_succ,adj]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => steps S 0 (S i * S j))
      (fun a _ => nn _ _ _) (Finset.mem_univ j))
    simp [hj,mass]
  have even (n : ℕ) : 1 ≤ steps S (2*n) 1 :=
    (one_le_pow₀ two).trans (mult_pow S 2 n)
  apply ((limit_steps_of_two even ht).div_const (Fintype.card I : ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he (k : ℕ) : pReturn S k = steps S k 1 / ((Fintype.card I : ℝ)^k) := by
    rw [steps_count]
    simp [pReturn,mass]
  rw [he,Real.div_rpow (nn _ _ _) (by positivity),Real.pow_rpow_inv_natCast
    (by positivity) (show 2*n ≠ 0 by omega)]

theorem sym_real {G I : Type} [Group G] [Fintype I] [Group.ResiduallyFinite G]
    {S : I → G} (h : Sym S) {x : ℝ} (hx : x < Fintype.card I)
    (ht : Top S x) : symDegree (Fintype.card I) (x / Fintype.card I) := by
  have hi : Infinite G := by
    by_contra! hh
    obtain ⟨l,hxl,hl⟩ := exists_between hx
    obtain ⟨f,pf,hf⟩ := super_of_bound_of_words h.word ht.1 hxl
    let := Fintype.ofFinite G
    obtain ⟨g,_,hg⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    have e := (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      hg (g * S i) (Finset.mem_univ _)).trans (hf g)
    apply hl.not_ge
    apply le_of_mul_le_mul_right _ (pf g)
    simpa using e
  have nz : 0 < (Fintype.card I : ℝ) := ht.1.1.trans_lt hx
  refine ⟨G,I,_,_,S,hi,inferInstance,rfl,h.inj,h.nontriv,h.rev,h.gen,?_⟩
  exact sym_limit h nz ht

theorem Bundle.realize {k : ℕ} {A : ℝ → ℝ} {x : ℝ} (h : Bundle k b k A)
    (hb : 1 ≤ b) (hd : 20*b ≤ √k) (hx : x ≤ 4 * √k)
    (lo : ∀ w ∈ Window k, x ≤ w⁻¹ + A w) (up : ∃ w ∈ Window k, w⁻¹ + A w ≤ x) :
    symDegree k (x / k) := by
  obtain ⟨m,P,hp,ha⟩ := h
  have dp : 0 < √k := by linarith
  have hd' := sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  have hk : 0 < (k : ℝ) := by nlinarith
  have : NeZero m := ⟨fun hm => by subst m; simp at hp; simp [← hp] at hk⟩
  have : Group.ResiduallyFinite (Mixed P) := mixed_rf P
  have hc : Fintype.card (Σ i, (P i).I) = k := by rw [Fintype.card_sigma]; exact hp
  obtain ⟨y,hy⟩ := top_exists (marked P)
  have hu : y ≤ x := by
    obtain ⟨w,hw,he⟩ := up
    rw [← ha w hw] at he
    exact (hy.2 (super_bound _ (mixed_upper P hw
      (lt_of_lt_of_le (by positivity : 0 < 1 / (4 * √k)) hw.1)))).trans he
  have hl : x ≤ y := by
    by_contra! he
    obtain ⟨z,hz,hz'⟩ := exists_between he
    obtain ⟨w,hw,hw'⟩ := mixed_lower hb hd (by exact_mod_cast hp)
      (super_of_bound_of_words (mixed_sym P).word hy.1 hz) (hz'.le.trans hx)
    rw [ha w hw] at hw'
    exact hz'.not_ge ((lo w hw).trans hw')
  have hf : y < Fintype.card (Σ i, (P i).I) := by rw [hc]; nlinarith
  simpa only [hc,le_antisymm hu hl] using sym_real (mixed_sym P) hf hy

end
end SpectralRadii.Walk
