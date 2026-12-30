module

public import Proofs.Block

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset

lemma decay (g : F) :
    (∑ a ∈ moves, (1/2:ℝ)^(len (a*g)+1)) ≤ 7/2*(1/2:ℝ)^(len g+1) := by
  let f (x : ℝ) := (1/2:ℝ)^⌊x+1⌋₊
  have h := radial g f (by norm_num [f])
  have e (k : ℕ) : ⌊(k:ℝ)+1⌋₊ = k+1 := by exact_mod_cast Nat.floor_natCast (R := ℝ) (k+1)
  have e' (k : ℕ) : ⌊(k:ℝ)+1+1⌋₊ = k+1+1 := by
    exact_mod_cast Nat.floor_natCast (R := ℝ) (k+1+1)
  simp only [f,e',e,sub_add_cancel,Nat.floor_natCast] at h
  refine h.trans_eq ?_
  rw [pow_succ,pow_succ]; ring

lemma growth (g : F) :
    (∑ a ∈ moves, (2:ℝ)^len (a*g)) ≤ 8*2^len g := by
  have e (a) (ha : a ∈ moves) : (2:ℝ)^len (a*g) ≤ 2^(len g+1) :=
    pow_le_pow_right₀ (by norm_num) (lower (Path.step ha (freePath g)))
  refine (sum_le_sum e).trans_eq ?_
  rw [sum_const,size,nsmul_eq_mul,pow_succ]
  push_cast; ring

namespace Seed
abbrev Cy (m : ℕ) := Multiplicative (ZMod (m+1))
def walk (m : ℕ) := mix moves (univ : Finset (Cy m))
def degree (m : ℕ) : ℝ := 4 + ((m:ℝ)+1)
def ratio (m : ℕ) := 1-1/(2*degree m)
def pace (m : ℕ) := 1+4/degree m

variable (m : ℕ)
lemma deg : ((walk m).card:ℝ) = degree m := by
  have h := sum_mix absent (univ : Finset (Cy m)) (fun _ => 1)
  simpa [walk,Cy,size,ZMod.card,degree] using h

lemma path (z : F × Cy m) : Path (walk m) (len z.1+1) z := by
  have l := (freePath z.1).map (MonoidHom.inl F (Cy m)) (T := walk m)
    (fun s h => mix_mem.mpr (.inl ⟨s,h,rfl⟩))
  have r : (1,z.2) ∈ walk m := mix_mem.mpr (.inr ⟨_,mem_univ _,rfl⟩)
  simpa [MonoidHom.inl] using Path.step r l

lemma weight : Weight (walk m) (ratio m) := by
  refine ⟨fun z => (1/2:ℝ)^(len z.1+1),fun _ => by positivity,?_⟩
  intro z
  rw [deg,walk,sum_mix absent]
  simp only [Prod.fst_mul,one_mul,sum_const,nsmul_eq_mul,card_univ,Cy,
    Fintype.card_multiplicative,ZMod.card,Nat.cast_succ]
  have p : 0 < degree m := by unfold degree; positivity
  have e : ratio m * degree m = 7/2+((m:ℝ)+1) := by
    rw [ratio,sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
    field_simp
    unfold degree; ring
  rw [e,add_mul (7/2:ℝ)]
  exact add_le_add (decay _) le_rfl

lemma bound (z : F × Cy m) :
    (∑ s ∈ walk m, (2:ℝ)^len (s*z).1)/(walk m).card ≤ pace m*2^len z.1 := by
  have p : 0 < degree m := by unfold degree; positivity
  rw [deg,div_le_iff₀ p,walk,sum_mix absent]
  simp only [Prod.fst_mul,one_mul,sum_const,nsmul_eq_mul,card_univ,Cy,
    Fintype.card_multiplicative,ZMod.card,Nat.cast_succ]
  rw [mul_right_comm,pace,add_mul (1:ℝ),div_mul_cancel₀ _ p.ne']
  unfold degree
  linarith [growth z.1]

lemma moment (n : ℕ) :
    mean (walk m) n (fun z => (2:ℝ)^len z.1) ≤ pace m^n := by
  induction n with
  | zero => simp [mean,len]
  | succ n ih =>
    rw [mean,pow_succ']
    refine (mean_mono _ n (bound m)).trans ?_
    rw [mean_mul]
    exact mul_le_mul_of_nonneg_left ih (by unfold pace degree; positivity)

theorem block : Block (walk m) (ratio m) (pace m) := by
  refine ⟨mix_mem.mpr (.inr ⟨1,mem_univ _,rfl⟩),?_,fun z => (path m z).minimal,weight m,
    2,by norm_num,?_⟩
  · intro s hs
    rcases mix_mem.mp hs with ⟨a,ha,rfl⟩|⟨a,_,rfl⟩
    · exact mix_mem.mpr (.inl ⟨_,inv_mem ha,by simp⟩)
    exact mix_mem.mpr (.inr ⟨a⁻¹,mem_univ _,by simp⟩)
  intro n
  have q (z : F × Cy m) : (2:ℝ)^length (walk m) z ≤ 2*2^len z.1 := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (path m z).upper
  refine (mean_mono _ n q).trans ?_
  rw [mean_mul]
  exact mul_le_mul_of_nonneg_left (moment m n) (by norm_num)

lemma shrink : 0 < ratio m ∧ ratio m < 1 := by
  have e : 1 < 2*degree m := by unfold degree; linarith [Nat.cast_nonneg (α := ℝ) m]
  unfold ratio
  constructor
  · exact sub_pos.mpr ((div_lt_one (by linarith)).mpr e)
  exact sub_lt_self _ (by unfold degree; positivity)

lemma slow (k : ℕ) : ∃ m : ℕ, pace m ^ k ≤ 2 := by
  have t : Tendsto degree atTop atTop :=
    tendsto_atTop_mono (f := Nat.cast) (by intro n; unfold degree; linarith)
      tendsto_natCast_atTop_atTop
  have h : Tendsto (fun m => pace m ^ k) atTop (nhds 1) := by
    simpa [pace] using ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (4:ℝ))).div_atTop t)).pow k
  exact (h.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))).exists

end Seed
end Cheeger.Speed
