module

public import Proofs.Family

/-! A common sequence of monic parametrizations with independent residues. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter Finset

variable {d m N q L H : ℕ} {w c r : Fin d → ℕ} {z : ℕ → Fin d → ℕ}
    {P : ℤ[X]} {a : ℕ → ℕ}

lemma seed_nice (q : ℕ) (hl : 0 < L) (c : ℕ) : Nice (seed q L c) := by
  obtain ⟨h,e⟩ := climb_lead (c:ℤ) ((q-1:ℕ):ℤ) hl monic_one
  refine ⟨h,by unfold seed; omega,?_⟩
  intro i
  simp only [seed,climb,mul_one,coeff_add,coeff_C,coeff_C_mul_X_pow,←pow_mul,coeff_X_pow]
  split_ifs <;> omega

lemma cargo_pos (q : ℕ) (hl : 0 < L) (c z : Fin d → ℕ) : Pos (cargo q L c z) := by
  have all (I : Finset (Fin d)) : Pos (∏ i ∈ I, (seed q L (c i))^z i) := by
    induction I using Finset.induction_on with
    | empty => rw [prod_empty]; exact Pos.one
    | @insert i I hi ih =>
      rw [prod_insert hi]
      exact ((seed_nice _ hl _).2.2.pow _).mul ih
  exact all univ

lemma Nice.pair {W : ℤ[X]} (p : Nice P) (mw : W.Monic) (pw : Pos W) {k : ℕ} (hk : 0 < k) :
    Nice (P^k * W) := by
  refine ⟨(p.1.pow _).mul mw,?_,(p.2.2.pow _).mul pw⟩
  rw [(p.1.pow _).natDegree_mul mw,natDegree_pow]
  exact (Nat.mul_pos hk p.2.1).trans_le (Nat.le_add_right _ _)

def coordinate (q L : ℕ) (P : ℤ[X]) (w c : Fin d → ℕ) (i : Fin d) : ℤ[X] :=
  P ^ w i * seed q L (c i)

lemma coordinate_value (q L : ℕ) (p : Nice P) (w c : Fin d → ℕ) (i : Fin d) (t : ℕ) :
    input (coordinate q L P w c i) t = input P t ^ w i * advance q L (c i) t := by
  change ((P^w i * seed q L (c i)).eval (tower t:ℤ)).toNat = _
  rw [eval_mul,eval_pow,seed_eval,←(p.bound t).2,←Nat.cast_pow,←Nat.cast_mul,Int.toNat_natCast]

lemma unpack (x : ℕ) (w y z : Fin d → ℕ) :
    output (fun i => x^w i * y i) z = x^(linear w z) * output y z := by
  simp only [output,mul_pow,prod_mul_distrib,←pow_mul,prod_pow_eq_pow_sum,linear]

lemma marked_upper {t x B : ℕ} (h : 2 ≤ x) (freight : Freight q H t r c)
    (sz : Sizes (fun i => linear w (z i)) m N)
    (wt : ∀ i < m, totalDeg (z i) ≤ linear w (z i))
    {j : ℕ} (hj : j < m) (costs : ∀ i < j, Easy t B ((x:ℤ)^linear w (z i)-1)) :
    jointVector z j (fun i => x^w i * c i) ≤ 1+t+m*(B+N*(H+1)+d+2) := by
  let f (i : ℕ) := output (fun k => x^w k * c k) (z i)
  have pay : Builds f j (1+t+j*(B+N*(H+1)+d+2)) := by
    apply build_budget
    · intro i _
      exact out_pos (fun l => Nat.mul_pos (Nat.pow_pos (by omega : 0 < x)) (freight l).1) _
    intro i hi
    have e := (costs i hi).add (Easy.one t 0)
    rw [sub_add_cancel] at e
    unfold f
    rw [unpack,Nat.cast_mul,Nat.cast_pow]
    have bound := Nat.mul_le_mul_right (H+1) ((wt i (hi.trans hj)).trans
      (sz.2 _ (hi.trans hj)).2.le)
    exact (e.mul (freight.easy _)).mono le_rfl (by omega)
  change familyCost f j ≤ _
  exact pay.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _)

lemma parametrized {m : ℕ} (hm : 0 < m) (ind : Independent z m) (pos : ∀ j < m, z j ≠ 0)
    (B : ℕ) (hq : 0 < q) (r : Fin d → ℕ) :
    ∃ (U : Fin d → ℤ[X]) (V : ℕ → ℤ[X]), (∀ i, Nice (U i)) ∧ (∀ j < m, Nice (V j)) ∧
      (∀ j t, output (fun i => input (U i) t) (z j) = input (V j) t) ∧
      ∀ᶠ t : ℕ in atTop, (∀ i, input (U i) t ≡ r i [MOD q]) ∧
        vectorGap z m (fun i => input (U i) t) B := by
  obtain ⟨w,hw,positive,ob⟩ := specialize z m ind pos
  let a (j : ℕ) := linear w (z j)
  let N := (range m).sup a + 1
  have sz : Sizes a m N := ⟨Nat.succ_pos _,fun j hj =>
    ⟨positive j hj,Nat.lt_succ_of_le (le_sup (mem_range.mpr hj))⟩⟩
  have wt (i : ℕ) (_hi : i < m) : totalDeg (z i) ≤ a i :=
    sum_le_sum (fun j _ => Nat.le_mul_of_pos_left _ (hw j))
  obtain ⟨L,e,phase⟩ := phase_exists hq
  obtain ⟨H,hH⟩ := prepared phase hq sz wt hm ob r
  obtain ⟨K,hK⟩ := upgrade (W:=1) sz.1 H L (by simp) (fun _ _ => by rw [one_pow]; exact Pos.one)
    hq 1
  let R := fare q H L
  let F (k : ℕ) := 1+m*(k+N*(R+1)+d+2)+B
  obtain ⟨s,x,c,hx,ub,stock,res,freight,gaps⟩ := hH (ahead (H+N+2) K F)
  obtain ⟨v,vn,modulo,move⟩ := hK s x stock
  let G := climb (x:ℤ) v L 1
  obtain ⟨hp,dg⟩ := climb_lead x v phase.pos (monic_one (R:=ℤ))
  have gp : Nice G := by
    refine ⟨hp,by unfold G; have := phase.pos; omega,?_⟩
    intro j
    simp only [G,climb,mul_one,coeff_add,coeff_C,coeff_C_mul_X_pow,←pow_mul,coeff_X_pow]
    split_ifs <;> omega
  have prev := many_transfer (v:=v) sz wt hx ub freight gaps monic_one (by simp)
    (fun _ _ => by rw [one_pow]; exact Pos.one) phase.pos (fun t ht => (move t ht).2)
  let U := coordinate q L G w c
  let V (j : ℕ) := G^a j * cargo q L c (z j)
  have point (t : ℕ) : (fun i => input (U i) t) =
      fun i => input G t ^ w i * advance q L (c i) t :=
    funext fun i => coordinate_value q L gp w c i t
  refine ⟨U,V,fun i => gp.pair (seed_nice _ phase.pos _).1 (seed_nice _ phase.pos _).2.2 (hw i),
    fun j hj => gp.pair (cargo_monic _ phase.pos _ _) (cargo_pos _ phase.pos _ _) (positive j hj),
    ?_,?_⟩
  · intro j t
    rw [point,unpack]
    exact (cargo_value _ (gp.bound t).2 q L c (z j) (a j)).symm
  filter_upwards [prev,eventually_ge_atTop s] with t old ht
  rw [point]
  have cargos := freight.next phase hq ht (le_refl R)
  constructor
  · intro i
    have modx : input G t ≡ 1 [MOD q] := by
      apply Int.natCast_modEq_iff.mp
      rw [(gp.bound t).2,Nat.cast_one]
      exact phase.land res modulo t
    rw [show input (U i) t = _ from congrFun (point t) i]
    simpa using (modx.pow (w i)).mul (cargos i).2.2
  intro j hj hjm
  obtain ⟨k,hk,hg⟩ := old j hj hjm
  have le := marked_upper (w:=w) ((tower_big t).trans (gp.bound t).1) cargos sz wt hjm hk
  rw [unpack]
  change _ < length (input G t ^ a j * _)
  unfold F at hg
  change t+_ < length (input G t ^ a j * _) at hg
  omega

end PolyPowers
