module

public import Proofs.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A cut with a power-of-two shadow and arbitrarily small error
even after retransmission through all remaining squarings. -/
@[expose] public noncomputable section
namespace AMC
open Filter Set Topology

variable {C D : ℕ} {R ε τ : ℝ} {f : ℕ → ℕ}

lemma runs (gen : Generic τ)
    (bounds : ∀ᶠ t : ℕ in atTop, Reaches (f t) (t+C) ∧ |lg (f t)-lg (tower t^D)| ≤ R) :
    ∃ (s t : ℕ → ℕ) (A : ℕ → ℕ → ℕ), Tendsto t atTop atTop ∧
      (∀ i, t i+C = ⌊τ*2^(s i)⌋₊) ∧ (∀ i, Chain (A i) (t i+C)) ∧
      (∀ i, A i (t i+C) = f (t i)) ∧ (∀ i, |lg (f (t i))-lg (tower (t i)^D)| ≤ R) ∧
      Tendsto (fun n => scale (A n) (t n+C)) atTop (𝓝 ((D:ℝ)/2^C)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp bounds
  have grow : Tendsto (fun i : ℕ => ⌊τ*2^i⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_const_mul_atTop_of_pos (by linarith [gen.1] : 0 < τ)).mpr
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
  have choose (n : ℕ) : ∃ s : ℕ, n+k+C ≤ ⌊τ*2^s⌋₊ :=
    (grow.eventually (eventually_ge_atTop _)).exists
  choose s hs using choose
  let t (i : ℕ) := ⌊τ*2^(s i)⌋₊-C
  have ge (i : ℕ) : i+k ≤ t i := by unfold t;have := hs i;omega
  have tup : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_add_right _ _).trans (ge i)) tendsto_id
  choose A hA eq using fun i => (hk (t i) (by have := ge i;omega)).1
  have diff (i : ℕ) := (hk (t i) (by have := ge i;omega)).2
  refine ⟨s,t,A,tup,fun i => by unfold t;have := hs i;omega,hA,eq,diff,?_⟩
  let x : ℝ := D/2^C
  have hv := vanishing (tendsto_const_nhds (x:=R))
    (tendsto_atTop_mono (fun i => Nat.le_add_right (t i) C) tup)
  have hu : Tendsto (fun i => x+R/(2:ℝ)^(t i+C)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x) |>.add hv)
  have hl : Tendsto (fun i => x-R/(2:ℝ)^(t i+C)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x) |>.sub hv)
  have b (i : ℕ) : |scale (A i) (t i+C)-x| ≤ R/(2:ℝ)^(t i+C) := by
    have e : x = lg (tower (t i)^D) / 2^(t i+C) := by
      rw [lg_pow,tower_lg,pow_add]
      unfold x
      field_simp
    rw [scale,eq,e,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(t i+C))]
    exact div_le_div_of_nonneg_right (diff i) (by positivity)
  exact hl.squeeze hu (fun i => by dsimp;linarith [abs_le.mp (b i)])
    (fun i => by dsimp;linarith [abs_le.mp (b i)])

set_option maxHeartbeats 1200000 in
lemma soft_alignment (L : ℕ) (hD : 0 < D) (hR : 0 < R) (he : 0 < ε)
    (bounds : ∀ᶠ t : ℕ in atTop, Reaches (f t) (t+C) ∧ |lg (f t)-lg (tower t^D)| ≤ R) :
    ∃ t d c a h m, L ≤ t ∧ d < c ∧ c+2 ≤ t ∧
      Chain a (t+C) ∧ a (t+C) = f t ∧ Quiet a (t+C) d c ∧
      h ≤ t ∧ L ≤ h ∧ d+(t+C-c)+1 < h ∧ 0 < m ∧
      tower h ^ m ≤ a c ∧ (lg (a c)-lg (tower h^m))*2^(t+C-c) ≤ ε := by
  obtain ⟨τ,gen⟩ := generic_exists
  obtain ⟨s,t,A,tup,floor,hA,eA,cl,ht⟩ := runs gen bounds
  let x : ℝ := D/2^C
  let δ := x / 2
  have hx : 0 < x := by unfold x;positivity
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B,hB⟩ := exists_nat_gt ((δ + 8) / δ)
  have hb : δ + 8 < B * δ := (div_lt_iff₀ hd).mp hB
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (ht.eventually (le_mem_nhds (show δ < x by
    dsimp [δ]; linarith)))
  choose v hv hmem using fun n : ℕ =>
    (hA (n+n₀)).vector hd (h₀ _ (Nat.le_add_left _ _)) hb
  obtain ⟨w,_,φ,hφ,hvlim⟩ := isCompact_Icc.tendsto_subseq hv
  let z (n : ℕ) := φ n + n₀
  have htφ : Tendsto z atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) n₀) hφ.tendsto_atTop
  have hh (t : Fin B) : Tendsto (fun n => v (φ n) t) atTop (𝓝 (w t)) :=
    tendsto_pi_nhds.mp hvlim t
  have h0 : ∀ᶠ n in atTop, ∀ t, v (φ n) t = 0 → w t = 0 :=
    eventually_all.mpr fun t => eq_limit (hh t) tendsto_const_nhds
  have eqs : ∀ᶠ n in atTop, ∀ i j, v (φ n) i = v (φ n) j → w i = w j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eq_limit (hh i) (hh j)
  have hl : ∀ᶠ n in atTop, ∀ u, v (φ n) u = scale (A (z n)) (t (z n)+C) → w u = x :=
    eventually_all.mpr fun u => eq_limit (hh u) (ht.comp htφ)
  have hs : ∀ᶠ n in atTop, ∀ u j k, ∀ p q : ℕ,
      v (φ n) u = v (φ n) j / 2^p + v (φ n) k / 2^q →
      ∃ u' z', Operand (w j) p u' ∧ Operand (w k) q z' ∧ w u = u' + z' :=
    eventually_all.mpr fun u => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => two_operands (hh u) (hh j) (hh k)
  obtain ⟨H,hH⟩ := add_eventually hh
  obtain ⟨J,hJ⟩ := dyadic_alignment w
  obtain ⟨P,hP⟩ := offset_limit w
  obtain ⟨M,hm,hM⟩ := threshold fun n u => (v (φ n) u-w u)*2^(t (z n)+C)
  obtain ⟨N,K,sep⟩ := eliminate_resonance gen hh (ε/2) M (by positivity) hm
  obtain ⟨K',hk'⟩ := pow_unbounded_of_one_lt M (by norm_num : 1 < (2:ℝ))
  let W := required (C+J) (3*B) (C+2+K+K')
  let T := W + H + J + L
  have ev := (tup.comp htφ).eventually (eventually_ge_atTop T)
  obtain ⟨n,nd,cap,pre,last,steps,add,eq,sz⟩ :=
    frequently_atTop.mp ((hM (max (M*2^P) (R*2^W))).and_eventually
      (h0.and (hl.and (hs.and (hH.and (eqs.and ev)))))) N
  let i := z n
  have size : W + H + J + L ≤ t i := sz
  obtain ⟨y,y0,hy,ey,rep⟩ := project_word (hA i) (hmem (φ n)) pre last steps (add _ _ (hA i))
  obtain ⟨b,hb',eb⟩ := nat_shadow (hA i) y0 hy
  have slots : Slots (A i) b (t i+C) (v (φ n)) w := by
    intro l hl'
    obtain ⟨u,vu,wu⟩ := rep _ hl'
    exact ⟨u,vu,(eq_div_iff (by positivity)).mpr (wu.symm.trans (eb _ hl').symm)⟩
  have align : Aligned b (t i+C) J := by
    intro l hl' e ee
    obtain ⟨u,_,wu⟩ := rep _ hl'
    apply hJ u l e
    rw [←wu,←eb l hl',ee,lg_pow,lg_two,mul_one]
  have target : b (t i+C) = tower (t i)^D := by
    apply lg_inj (hb'.1 _ le_rfl).1 (by have := tower_big (t i);positivity)
    rw [eb _ le_rfl,ey,lg_pow,tower_lg,pow_add]
    unfold x
    field_simp
  have close : lg (A i (t i+C)) - lg (b (t i+C)) ≤ R := by
    rw [eA,target];exact (abs_le.mp (cl i)).2
  have few := (hA i).few hd (h₀ i (Nat.le_add_left _ _)) (B:=B) (by linarith)
  obtain ⟨S,hS,hq⟩ := (hA i).marked
  obtain ⟨d,c,lo,hi,gap,none⟩ := quiet_gap
    (C:=C+J) (B:=3*B) (k:=C+2+K+K')
    (show W + (t i+C-W) ≤ t i+C by omega) S (by omega)
  have qc := hq d c (by omega) none
  obtain ⟨m,pm,em,le⟩ := quiet_anchor (hA i) hb' slots eq hD target close hR qc
    (by omega) (by omega : J ≤ d) (by omega) (by omega) (by omega : t i+C-d ≤ W) align (by omega)
  obtain ⟨u,vu,wu⟩ := slots c (by omega)
  have errEq := slots_err (by omega : c ≤ t i+C) vu wu
  have leM : err (A i) b (t i+C) c ≤ M :=
    errEq.le.trans (cap u ((errEq.ge.trans le).trans (le_max_right _ _)))
  have sep' := sep n nd (s i) (t i+C) (floor i) (A i) (hA i)
  have ez := early_bound (hA i) hb' slots
    (record_all (hA i) hb' slots steps (add _ _ (hA i))) hP (K:=K+K')
    (fun i' j k h => sep' i' j k (by omega)) (fun t' h => cap t' (h.trans (le_max_left _ _)))
    (hk'.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))) hm (show 0 < ε/2 by positivity)
    c (by omega) leM
  rw [err,em] at ez
  exact ⟨t i,d,c,A i,c-J,m,by omega,by omega,by omega,hA i,eA i,qc,by omega,by omega,by omega,pm,
    em.ge.trans (hb'.1 c (by omega)).2,by linarith⟩

end AMC
