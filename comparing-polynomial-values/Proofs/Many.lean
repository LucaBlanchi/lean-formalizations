module

public import Proofs.Cargo

/-! Lift the induction to several independently scaled inputs. The cheap
prefix tracks only the scalar powers. Bounded-cost multipliers are added
to the upper bound at the very last stage. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter Finset

def Marked {d : ℕ} (a : ℕ → ℕ) (z : ℕ → Fin d → ℕ) (m s x : ℕ) (c : Fin d → ℕ)
    (F : ℕ → ℕ) :=
  ∀ j, 0 < j → j < m → ∃ B, (∀ i < j, Easy s B ((x:ℤ)^a i-1)) ∧
    s + F B < length (x^a j * output c (z j))

def Prepared {d : ℕ} (a : ℕ → ℕ) (z : ℕ → Fin d → ℕ) (m N q : ℕ) (e : ℤ)
    (r : Fin d → ℕ) :=
  ∃ H, ∀ F : ℕ → ℕ, ∃ s x c, 2 ≤ x ∧ x^N ≤ tower (s+H) ∧ Stock N H s (x:ℤ) ∧
    Anchor q 1 e x ∧ Freight q H s r c ∧ Marked a z m s x c F

variable {d m s x N q H L : ℕ} {a : ℕ → ℕ} {z : ℕ → Fin d → ℕ}
    {c r : Fin d → ℕ} {W : ℤ[X]} {e : ℤ}

lemma cargo_value (P : ℤ[X]) {t : ℕ} (h : (input P t:ℤ) = P.eval (tower t:ℤ))
    (q L : ℕ) (c z : Fin d → ℕ) (j : ℕ) :
    input (P^j * cargo q L c z) t =
      input P t ^ j * output (fun i => advance q L (c i) t) z := by
  change ((P^j * cargo q L c z).eval (tower t:ℤ)).toNat = _
  rw [eval_mul,eval_pow,cargo_eval,←h,←Nat.cast_pow,←Nat.cast_mul,Int.toNat_natCast]

lemma prepared_one (N : ℕ) (e : ℤ) (hq : 0 < q) (r : Fin d → ℕ) (a : ℕ → ℕ)
    (z : ℕ → Fin d → ℕ) : Prepared a z 1 N q e r := by
  obtain ⟨H,s,x,hx,ub,stock,res⟩ := ready_one N e hq
  let c (i : Fin d) := r i + q
  let K := H + univ.sup c
  refine ⟨K,fun _ => ?_⟩
  have hk : H ≤ K := Nat.le_add_right _ _
  refine ⟨s,x,c,hx,ub.trans (tower_mono (by omega)),stock.enlarge hk,res,?_,?_⟩
  · intro i
    have le : c i ≤ univ.sup c := le_sup (mem_univ i)
    exact ⟨by unfold c; omega,(Easy.nat _ _).mono le_rfl (by unfold K; omega),
      by simp [Nat.ModEq,c]⟩
  intro j hj hj'
  omega

lemma many_transfer {F : ℕ → ℕ} {K : ℕ} {v : ℤ}
    (sz : Sizes a m N) (wt : ∀ i < m, totalDeg (z i) ≤ a i)
    (h : 2 ≤ x) (ub : x^N ≤ tower (s+H)) (freight : Freight q H s r c)
    (old : Marked a z m s x c (ahead (H+N+2) K F)) (hw : W.Monic) (u : W.coeff 0 = 1)
    (good : ∀ i < m, Pos (W^a i)) (hl : 0 < L)
    (move : ∀ t ≥ s, ∀ j ≤ 2*N, Pos (W^j) → ∀ B, Easy s B ((x:ℤ)^j-1) →
      Easy t (allowance K B) ((value x v L W t)^j-1)) :
    ∀ᶠ t : ℕ in atTop, Marked a z m t (input (climb x v L W) t)
      (fun i => advance q L (c i) t) F := by
  let P := climb x v L W
  obtain ⟨hp,dg⟩ := climb_lead x v hl hw
  have dp : 0 < P.natDegree := by unfold P; omega
  suffices hh : ∀ᶠ t : ℕ in atTop, ∀ j : Fin m, 0 < j.val → ∃ B,
      (∀ i < j.val, Easy t B ((input P t:ℤ)^a i-1)) ∧ t+F B <
      length (input P t ^ a j.val * output (fun i => advance q L (c i) t) (z j.val)) from
    hh.mono fun t ht j hj hlt => ht ⟨j,hlt⟩ hj
  apply eventually_all.mpr
  intro j
  by_cases hj : 0 < j.val
  · obtain ⟨B,hB,cost⟩ := old j hj j.isLt
    obtain ⟨pa,na⟩ := sz.2 j j.isLt
    have low : 2 ≤ x^a j * output c (z j) :=
      (h.trans (Nat.le_self_pow pa.ne' _)).trans (Nat.le_mul_of_pos_right _
        (out_pos (fun i => (freight i).1) _))
    have bound : x^a j * output c (z j) ≤ tower (s+(H+N+2)) := by
      have u₁ := (Nat.pow_le_pow_right (by omega : 0 < x) na.le).trans ub
      have u₂ := freight.size (z j)
      have u₃ := wt j j.isLt
      refine (Nat.mul_le_mul (u₁.trans (tower_mono (Nat.le_succ _))) u₂).trans ?_
      rw [←pow_succ',show s+(H+N+2)=s+H+1+(N+1) by omega,tower_add (s+H+1) (N+1)]
      exact Nat.pow_le_pow_right (show 0 < tower (s+H+1) by have := tower_big (s+H+1); omega)
        (le_trans (show totalDeg (z j)+1 ≤ N+1 by omega) (Nat.lt_two_pow_self (n:=N+1)).le)
    have mon := (hp.pow (a j)).mul (cargo_monic q hl c (z j))
    have deg : 0 < (P^a j * cargo q L c (z j)).natDegree := by
      rw [(hp.pow _).natDegree_mul (cargo_monic q hl c (z j)),natDegree_pow]
      exact (Nat.mul_pos pa dp).trans_le (Nat.le_add_right _ _)
    have con : (P^a j * cargo q L c (z j)).coeff 0 = ((x^a j * output c (z j) : ℕ):ℤ) := by
      have hh := climb_zero x v hl u
      rw [coeff_zero_eq_eval_zero] at hh
      have ce := X_pow_dvd_iff.mp (cargo_div q L c (z j)) 0 hl
      rw [coeff_sub,coeff_C_zero,sub_eq_zero,coeff_zero_eq_eval_zero] at ce
      rw [coeff_zero_eq_eval_zero,eval_mul,eval_pow,ce,Nat.cast_mul,Nat.cast_pow]
      unfold P; rw [hh]
    have lowcost := retain (s:=s+(H+N+2)) (C:=F (allowance K B)) mon deg low bound con
      (by unfold ahead at cost; omega)
    filter_upwards [lowcost,grow hp dp N,eventually_ge_atTop s] with t ht ht' hs
    intro _
    rw [cargo_value P ht'.1] at ht
    refine ⟨allowance K B,?_,ht⟩
    intro i hi
    rw [ht'.1]
    have hm := hi.trans j.isLt
    exact move t hs _ (by have := (sz.2 i hm).2; omega) (good _ hm) B (hB _ hi)
  exact Eventually.of_forall (fun _ z => False.elim (hj z))

lemma prepared {J : ℕ} (phase : Phase q J e) (hq : 0 < q)
    (sz : Sizes a m N) (wt : ∀ i < m, totalDeg (z i) ≤ a i)
    (hm : 0 < m) (ob : ObstructionFree a m) (r : Fin d → ℕ) : Prepared a z m N q e r := by
  induction m, hm using Nat.le_induction with
  | base => exact prepared_one _ _ hq _ _ _
  | succ m hm ih =>
    have sm (i : ℕ) (hi : i < m) := wt i (by omega)
    obtain ⟨H,hH⟩ := ih sz.take sm (fun j hj h => ob j hj (by omega))
    obtain ⟨W,hw,u,good,prior,bad⟩ := separator sz hm ob
    let L := J*((W^a m).natDegree+1)
    have bigger : (W^a m).natDegree < L :=
      (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ phase.pos)
    have ph : Phase q L e := phase.multiple (Nat.succ_pos _)
    obtain ⟨K,hK⟩ := upgrade sz.1 H L u good hq 0
    let D := L*2+W.natDegree
    let M := K+(D+1)*N+1+fare q H L
    refine ⟨M,?_⟩
    intro F
    obtain ⟨s,x,c,hx,ub,stock,res,freight,gaps⟩ := hH (ahead (H+N+2) K F)
    obtain ⟨v,_,_,move⟩ := hK s x stock
    let P := climb (x:ℤ) v L W
    obtain ⟨hp,dg⟩ := climb_lead x v ph.pos hw
    have dp : 0 < P.natDegree := by unfold P; omega
    let B := x^N
    have low (i : ℕ) (hi : i < m) : Easy s B ((x:ℤ)^a i-1) := by
      have zz : 1 ≤ x^a i := Nat.one_le_pow _ _ (by omega)
      have b : x^a i ≤ B := Nat.pow_le_pow_right (by omega) (sz.take.2 i hi).2.le
      simpa [Nat.cast_sub zz] using
        (Easy.nat (x^a i-1) s).mono le_rfl (show x^a i-1 ≤ B by omega)
    have neg := cargo_bad (by omega : 0 < (x:ℤ)) v bigger bad q (fun i => (freight i).1) (z m)
    have far := reject ((hp.pow (a m)).mul (cargo_monic q ph.pos c (z m)))
      (by rw [(hp.pow _).natDegree_mul (cargo_monic q ph.pos c (z m)),natDegree_pow]
          exact (Nat.mul_pos (sz.2 m (by omega)).1 dp).trans_le (Nat.le_add_right _ _))
      neg (F (allowance K B))
    have prev := many_transfer (v:=v) sz.take sm hx ub freight gaps hw u prior ph.pos
      (fun t ht => (move t ht).2)
    have anch : Anchor q 1 e (P.coeff 0) := by
      rw [show P.coeff 0 = (x:ℤ) from climb_zero _ _ ph.pos u]
      exact res
    obtain ⟨t,hs,⟨eq,lo,up⟩,hr,ht,hg⟩ :=
      ((eventually_ge_atTop s).and ((grow hp dp N).and ((phase.keep anch).and (far.and prev)))).exists
    let y := input P t
    have ev : (y:ℤ) = value x v L W t := eq
    refine ⟨t,y,_,lo,?_,?_,?_,freight.next ph hq hs (by unfold M; omega),?_⟩
    · refine up.trans (tower_mono ?_)
      rw [dg]; unfold M D; omega
    · rw [ev]
      exact (move t hs).1.enlarge (by unfold M; omega)
    · rw [ev]
      exact hr
    intro j hj hjm
    rcases (Nat.lt_succ_iff.mp hjm).eq_or_lt with rfl|h
    · rw [cargo_value P eq] at ht
      refine ⟨allowance K B,?_,ht⟩
      intro i hi
      rw [ev]
      exact (move t hs).2 _ (by have := (sz.take.2 i hi).2; omega)
        (prior _ hi) B (low _ hi)
    exact hg j hj h

end PolyPowers
