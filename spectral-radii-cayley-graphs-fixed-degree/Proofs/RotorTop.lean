module
public import Proofs.Transfer
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}
namespace Rotor
variable {G H I : Type} [Group G] [Group H] [AddCommGroup I] {S : I → G} {n : ℕ}

variable {v : Pos n → ℝ} {c l : ℝ} {f : G → ℝ}

omit [AddCommGroup I] in
theorem packet_positive (hv : ∀ i, 0 < v i) (hp : ∀ y, 0 < f y) (x : State n I G) :
    0 < packet S f v x := by
  exact Finset.sum_pos (fun i _ => mul_pos (hv _) (Finset.prod_pos fun j _ =>
    by unfold cell;split <;> apply hp)) Finset.univ_nonempty

omit [AddCommGroup I] in
theorem packet_bounds (hv : ∀ i, 0 < v i) (hp : ∀ y, 0 ≤ f y) (x : State n I G) :
    0 ≤ packet S f v x ∧ 0 ≤ ends S f v x ∧
      f (x 0).1 * ends S f v x ≤ 2 * packet S f v x := by
  have pn (i : Pos n) (j : Pos n) (z : G × I) : 0 ≤ cell S f i j z := by
    unfold cell;split <;> apply hp
  have pa (i : Pos n) : 0 ≤ v i * part S f x i :=
    mul_nonneg (hv _).le (Finset.prod_nonneg (fun _ _ => pn _ _ _))
  have re (i : Pos n) : 0 ≤ v i * rest S f x i :=
    mul_nonneg (hv _).le (Finset.prod_nonneg (fun _ _ => pn _ _ _))
  refine ⟨Finset.sum_nonneg fun i _ => pa i,add_nonneg (re _) (re _),?_⟩
  have hh (i : Pos n) : v i * part S f x i ≤ packet S f v x :=
    Finset.single_le_sum (f := fun i => v i * part S f x i) (fun j _ => pa j) (Finset.mem_univ _)
  simp_rw [split_part] at hh
  unfold ends
  linarith [hh 0, hh (Fin.last n)]

omit [AddCommGroup I] in
theorem packet_finite [Finite I] (hf : (support f).Finite) :
    (support (packet S f v)).Finite := by
  let A := (support f ×ˢ (univ : Set I))
  let B := A ∪ (fun z : G × I => (z.1 * (S z.2)⁻¹,z.2)) '' A
  have ha : A.Finite := hf.prod finite_univ
  have hb : B.Finite := ha.union (ha.image _)
  have : Finite B := hb
  refine (finite_range (fun u : Pos n → ↥B => fun i => (u i).val)).subset ?_
  intro x hx
  have mem (i : Pos n) : x i ∈ B := by
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro j _
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold cell
    split
    · exact not_ne_iff.mp fun h => hn (Or.inl ⟨h,mem_univ _⟩)
    exact not_ne_iff.mp fun h => hn (Or.inr ⟨((x i).1 * S (x i).2,(x i).2),
      ⟨h,mem_univ _⟩,by simp⟩)
  exact ⟨fun i => ⟨x i,mem i⟩,rfl⟩

theorem packet_origin (h : Mark S) (hv : ∀ i, 0 < v i)
    (hp : ∀ y, 0 ≤ f y) (hf : 0 < f 1) :
    0 < packet S f v (state h 1) := by
  change 0 < packet S f v zeroState
  have he (j : Pos n) : 0 ≤ v j * part S f (zeroState (n := n)) j :=
    mul_nonneg (hv _).le (Finset.prod_nonneg (fun _ _ => by unfold cell;split <;> apply hp))
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => v j * part S f zeroState j)
    (fun j _ => he j) (Finset.mem_univ (Fin.last n)))
  exact mul_pos (hv _) (Finset.prod_pos (fun i _ =>
    by unfold cell;rw [ite_eq_left (Fin.le_last i)];exact hf))

variable [Fintype I]

theorem rotor_top (hn : 1 < n) (h : Mark S) (ht : TransitiveMark S)
    (hv : PathMode n c l v) (hc : 0 < c) (hb : Top S (Fintype.card I * c)) :
    Top (shiftMark n h) ((Fintype.card I : ℝ)^2*l) := by
  let D : ℝ := Fintype.card I
  have dp : 0 < D := by unfold D;positivity
  obtain ⟨y,hy⟩ := top_exists (shiftMark n h)
  have hu : y ≤ D^2*l := by
    by_contra! hlt
    let e := (y-D^2*l)/(4*D)
    have ep : 0 < e := by unfold e;positivity
    have hh : D^2*l+2*D*e < y := by
      have he := (div_mul_cancel₀ (y-D^2*l) (by positivity : 4*D ≠ 0))
      unfold e;linarith
    obtain ⟨f,hp,hf⟩ := super_of_bound h hb.1 (show D*c < D*c+e by linarith)
    apply hh.not_ge
    apply hy.2
    apply super_bound
    refine ⟨packet S f v ∘ state h,fun _ => packet_positive hv.1 hp _,?_⟩
    intro g
    rw [transfer _ h (by omega) hv,comp_apply]
    let x := state h g
    obtain ⟨_,he,hu⟩ := packet_bounds (S := S) hv.1 (fun t => (hp t).le) x
    have he' := mul_le_mul_of_nonneg_right (hf (x 0).1) (mul_nonneg dp.le he)
    change D^2*l*packet S f v x + D * (adj S f (x 0).1 - D*c*f (x 0).1)*ends S f v x ≤
      (D^2*l+2*D*e)*packet S f v x
    linarith [mul_le_mul_of_nonneg_left hu (mul_nonneg dp.le ep.le)]
  have hl : D^2*l ≤ y := by
    by_contra! hlt
    obtain ⟨e,ep,ee⟩ := exists_between (by positivity : 0 < min (D*c) ((D^2*l-y)/(4*D)))
    have he := (lt_div_iff₀ (by positivity : 0 < 4*D)).mp (lt_min_iff.mp ee).2
    obtain ⟨f,h1,hp,hf,hs⟩ := exists_trial hb
      (sub_pos.mpr (lt_min_iff.mp ee).1) (sub_lt_self _ ep)
    have ht' : Trial (shiftMark n h) (D^2*l-2*D*e) := by
      refine ⟨packet S f v ∘ state h,packet_origin h hv.1 hp h1,
        fun _ => (packet_bounds hv.1 hp _).1,finite_states hn h ht (packet_finite hf),?_⟩
      intro g
      rw [transfer _ h (by omega) hv,comp_apply]
      let x := state h g
      obtain ⟨_,he',hu⟩ := packet_bounds (S := S) hv.1 hp x
      have hi := mul_le_mul_of_nonneg_right (hs (x 0).1) (mul_nonneg dp.le he')
      change (D^2*l-2*D*e)*packet S f v x ≤
        D^2*l*packet S f v x + D * (adj S f (x 0).1 - D*c*f (x 0).1)*ends S f v x
      linarith [mul_le_mul_of_nonneg_left hu (mul_nonneg dp.le ep.le)]
    linarith [trial_le_top (shift_sym hn h) ht' hy]
  rwa [le_antisymm hl hu]

end Rotor
end
end SpectralRadii.Walk
