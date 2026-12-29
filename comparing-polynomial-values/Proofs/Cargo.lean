module

public import Proofs.Vector

/-! Independent residue classes for all bases. Each multiplier is carried
to the next scale as the constant term of a monic polynomial. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter Finset

variable {d q L H s : ℕ} {e : ℤ}

lemma Phase.multiple (ph : Phase q L e) {k : ℕ} (hk : 0 < k) : Phase q (L*k) e := by
  refine ⟨Nat.mul_pos ph.pos hk,ph.fixed,fun t => ?_,ph.kill⟩
  rw [pow_mul]
  have eq : e^k ≡ e [ZMOD (q:ℤ)] := by
    induction k,hk using Nat.le_induction with
    | base => rw [pow_one]
    | succ k _ ih =>
      rw [pow_succ]
      exact (ih.mul_right e).trans (by rw [←sq]; exact ph.fixed)
  exact ((ph.evaluate t).pow k).trans eq

def advance (q L c t : ℕ) := c + (q-1)*tower t^L + (tower t^L)^2

def seed (q L c : ℕ) : ℤ[X] := climb c ((q-1:ℕ):ℤ) L 1

lemma seed_eval (q L c t : ℕ) :
    (seed q L c).eval (tower t : ℤ) = (advance q L c t : ℤ) := by
  simp [seed,advance,climb]

lemma advance_mod (ph : Phase q L e) (hq : 0 < q) (c t : ℕ) :
    advance q L c t ≡ c [MOD q] := by
  apply Int.natCast_modEq_iff.mp
  rw [←seed_eval]
  apply ph.land
  · exact Int.ModEq.refl _
  rw [Int.modEq_iff_dvd]
  exact ⟨-1,by rw [Nat.cast_sub hq]; ring⟩

lemma Easy.power {x : ℤ} (h : Easy s H x) (k : ℕ) : Easy s (k*(H+1)) (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Easy.one _ _
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul,←add_assoc]
    exact ih.mul h

lemma Easy.size {x : ℕ} (h : Easy s H x) : x ≤ tower (s+H+1) := by
  by_cases z : x = 0
  · simp [z]
  obtain ⟨a,ha,hold⟩ := tower_chain s
  obtain ⟨b,l,e,u,hb,_,i,hi,eq⟩ := h.pos (by omega) _ _ ha
    (fun j hj => ⟨1+j,by omega,hold _ hj⟩)
  rw [←eq]
  exact ((le_high le_rfl).trans (hb.size hi)).trans (tower_mono (by omega))

def Freight (q H s : ℕ) (r c : Fin d → ℕ) :=
  ∀ i, 0 < c i ∧ Easy s H (c i) ∧ c i ≡ r i [MOD q]

def fare (q H L : ℕ) := H + (q+L+2) + (2*(L+1)) + 1

lemma Freight.next {r c : Fin d → ℕ} (h : Freight q H s r c) (ph : Phase q L e)
    (hq : 0 < q) {t : ℕ} (ht : s ≤ t) {K : ℕ} (hk : fare q H L ≤ K) :
    Freight q K t r (fun i => advance q L (c i) t) := by
  intro i
  obtain ⟨pos,easy,modulo⟩ := h i
  refine ⟨by unfold advance; positivity,?_,(advance_mod ph hq _ _).trans modulo⟩
  have y := (Easy.stage t 0).power L
  have u := ((easy.mono ht le_rfl).add ((Easy.nat (q-1) t).mul y)).add (y.power 2)
  unfold advance
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow]
  exact u.mono le_rfl (by unfold fare at hk; omega)

lemma out_pos {c : Fin d → ℕ} (h : ∀ i, 0 < c i) (z : Fin d → ℕ) : 0 < output c z :=
  prod_pos fun i _ => Nat.pow_pos (h i)

lemma Freight.size {r c : Fin d → ℕ} (h : Freight q H s r c) (z : Fin d → ℕ) :
    output c z ≤ tower (s+H+1)^totalDeg z := by
  unfold totalDeg output
  rw [←prod_pow_eq_pow_sum]
  exact prod_le_prod fun i _ => Nat.pow_le_pow_left (h i).2.1.size _

lemma Freight.easy {r c : Fin d → ℕ} (h : Freight q H s r c) (z : Fin d → ℕ) :
    Easy s (totalDeg z * (H+1)+d) (output c z : ℤ) := by
  have all (I : Finset (Fin d)) :
      Easy s ((∑ i ∈ I, z i)*(H+1)+I.card) (∏ i ∈ I, (c i:ℤ)^z i) := by
    induction I using Finset.induction_on with
    | empty => rw [prod_empty]; exact Easy.one _ _
    | @insert i I hi ih =>
      rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi,add_mul]
      exact (((h i).2.1.power _).add_mul ih).2.mono le_rfl (by omega)
  simpa [output,totalDeg] using all univ

def cargo (q L : ℕ) (c z : Fin d → ℕ) : ℤ[X] := ∏ i, (seed q L (c i))^z i

lemma cargo_monic (q : ℕ) (hl : 0 < L) (c z : Fin d → ℕ) :
    (cargo q L c z).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (climb_lead _ _ hl monic_one).1.pow _

lemma cargo_eval (q L : ℕ) (c z : Fin d → ℕ) (t : ℕ) :
    (cargo q L c z).eval (tower t:ℤ) =
      (output (fun i => advance q L (c i) t) z : ℤ) := by
  simp [cargo,eval_prod,seed_eval,output]

lemma cargo_div (q L : ℕ) (c z : Fin d → ℕ) :
    X^L ∣ cargo q L c z - C (output c z : ℤ) := by
  have all (I : Finset (Fin d)) : X^L ∣
      (∏ i ∈ I, (seed q L (c i))^z i) - ∏ i ∈ I, C (c i:ℤ)^z i := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      have div : X^L ∣ seed q L (c i) - C (c i:ℤ) :=
        ⟨C ((q-1:ℕ):ℤ)+X^L,by unfold seed climb; ring⟩
      have step := dvd_trans div (sub_dvd_pow_sub_pow _ _ (z i))
      rw [prod_insert hi,prod_insert hi]
      generalize ((seed q L (c i))^z i) = a at step ⊢
      generalize (C (c i:ℤ)^z i) = b at step ⊢
      generalize (∏ i ∈ I, (seed q L (c i))^z i) = u at ih ⊢
      generalize (∏ i ∈ I, C (c i:ℤ)^z i) = v at ih ⊢
      rw [show a*u-b*v=(a-b)*u+b*(u-v) by ring]
      exact dvd_add (dvd_mul_of_dvd_left step _) (dvd_mul_of_dvd_right ih _)
  simpa [cargo,output,map_prod] using all univ

lemma cargo_bad {x : ℤ} (hx : 0 < x) (v : ℤ) {b : ℕ} {W : ℤ[X]}
    (hl : (W^b).natDegree < L) (fail : ¬ Pos (W^b))
    (q : ℕ) {c : Fin d → ℕ} (hc : ∀ i, 0 < c i) (z : Fin d → ℕ) :
    ¬ Pos ((climb x v L W)^b * cargo q L c z) := by
  unfold Pos at fail
  push Not at fail
  obtain ⟨i,hi⟩ := fail
  have low : i < L := by
    by_contra! h
    rw [coeff_eq_zero_of_natDegree_lt (hl.trans_le h)] at hi
    omega
  have div : X^L ∣ climb x v L W - C x * W := by
    refine ⟨(C v + X^L)*W,?_⟩
    unfold climb
    ring
  have div' := dvd_trans div (sub_dvd_pow_sub_pow (climb x v L W) (C x * W) b)
  have eq := X_pow_dvd_iff.mp div' i low
  rw [coeff_sub,mul_pow,←map_pow,coeff_C_mul] at eq
  have e := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (cargo_div q L c z)
    ((climb x v L W)^b)) i low
  rw [mul_sub,coeff_sub,coeff_mul_C] at e
  intro good
  have := good i
  have neg : (climb x v L W ^ b).coeff i < 0 := by
    have := mul_neg_of_pos_of_neg (pow_pos hx b) hi
    omega
  have := mul_neg_of_neg_of_pos neg (show (0:ℤ) < output c z by exact_mod_cast out_pos hc z)
  omega

end PolyPowers
