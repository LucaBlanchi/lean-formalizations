module

public import Proofs.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Stretching a squaring run and replaying its suffix at the same overhead. -/
@[expose] public section
namespace AMC
open Filter Set Topology Polynomial

variable {a : ℕ → ℕ} {r c d h m : ℕ}

theorem Chain.keep_squares (ha : Chain a r) (k : ℕ) :
    ∃ b, Chain b (r+k) ∧ (∀ j ≤ r, b j = a j) ∧ b (r+k) = a r ^ (2^k) := by
  induction k with
  | zero => exact ⟨a,ha,fun _ _ => rfl,by simp⟩
  | succ k ih =>
    obtain ⟨b,hb,hba,e⟩ := ih
    obtain ⟨w,hw,hwb,ew⟩ := hb.append (le_refl _) (le_refl _) (.inr rfl)
    exact ⟨w,hw,fun j hj => by rw [hwb _ (by omega),hba _ hj],
      by rw [← add_assoc,ew,e,← sq,pow_succ 2 k,pow_mul]⟩

def Replay (p : ℕ → ℤ[X]) (a : ℕ → ℕ) (d c h l : ℕ) : Prop :=
  (∀ i ≤ l, i ≤ d ∨ c ≤ i → PositiveCoeffs (p i) ∧
    (p i).eval 1 ≤ ((high a d : ℤ)^(2^(i-c))) ∧ (p i).eval (tower h : ℤ) = a i) ∧
  ∀ k : ℕ, ∃ b, Chain b (l+k) ∧ ∀ i ≤ l, i ≤ d ∨ c ≤ i →
    ∃ j ≤ l+k, (b j : ℤ) = (p i).eval (tower (h+k) : ℤ)

theorem replay_start (ha : Chain a c) (hd : d < c) (he : a c = tower h ^ m) :
    ∃ p, Replay p a d c h c := by
  let p (i : ℕ) : ℤ[X] := if i ≤ d then C (a i : ℤ) else X^m
  have two := high_two a d
  refine ⟨p,?_,fun k => ?_⟩
  · intro i hi _
    unfold p
    split
    · rename_i hl
      rw [eval_C,eval_C,Nat.sub_eq_zero_of_le hi,pow_zero,pow_one]
      exact ⟨PositiveCoeffs.const _,by exact_mod_cast le_high hl,rfl⟩
    rename_i hl
    have := show i = c by omega
    subst i
    rw [eval_pow,eval_X,eval_pow,eval_X,one_pow,Nat.sub_self,pow_zero,pow_one,he]
    exact ⟨PositiveCoeffs.power _,by omega,by simp⟩
  obtain ⟨b,hb,hba,e⟩ := ha.keep_squares k
  refine ⟨b,hb,fun i hi _ => ?_⟩
  by_cases hl : i ≤ d
  · exact ⟨i,by omega,by simp [p,hl,hba i hi]⟩
  refine ⟨c+k,le_rfl,?_⟩
  simp only [p,ite_eq_right hl,eval_pow,eval_X,e,he,tower_add,Nat.cast_pow,← pow_mul]
  rw [mul_comm m]

theorem replay_step {p : ℕ → ℤ[X]} {i u v : ℕ} (ht : Replay p a d c h i) (hi : c ≤ i)
    (hu : u ≤ i) (hv : v ≤ i) (uok : u ≤ d ∨ c ≤ u) (vok : v ≤ d ∨ c ≤ v)
    (e : a (i+1) = a u + a v ∨ a (i+1) = a u * a v) :
    ∃ q, Replay q a d c h (i+1) := by
  let z := if a (i+1) = a u + a v then p u + p v else p u * p v
  let q (l : ℕ) := if l ≤ i then p l else z
  have last : q (i+1) = z := by simp [q]
  have two := high_two a d
  let M := (high a d : ℤ)^(2^(i-c))
  have side (j : ℕ) (hj : j ≤ i) (ok : j ≤ d ∨ c ≤ j) :
      PositiveCoeffs (p j) ∧ (p j).eval 1 ≤ M ∧ (p j).eval (tower h : ℤ) = a j := by
    obtain ⟨hpos,hle,he⟩ := ht.1 j hj ok
    exact ⟨hpos,hle.trans (pow_le_pow_right₀ (by omega)
      (Nat.pow_le_pow_right (by decide) (by omega))),he⟩
  obtain ⟨pu,bu,eu⟩ := side _ hu uok
  obtain ⟨pv,bv,ev⟩ := side _ hv vok
  refine ⟨q,?_,fun k => ?_⟩
  · intro l hl ok
    by_cases hli : l ≤ i
    · simp only [q,ite_eq_left hli]; exact ht.1 _ hli ok
    rw [show l = i+1 by omega,last,show i+1-c = i-c+1 by omega,pow_succ,pow_mul]
    change PositiveCoeffs z ∧ z.eval 1 ≤ M^2 ∧ _
    unfold z
    split
    · rename_i hz
      have hm : 2 ≤ M := by
        unfold M
        exact_mod_cast two.trans (Nat.le_self_pow (by positivity : 2^(i-c) ≠ 0) _)
      refine ⟨pu.add pv,by rw [eval_add]; nlinarith,?_⟩
      rw [eval_add,eu,ev,hz,Nat.cast_add]
    rename_i hz
    refine ⟨pu.mul pv,?_,by rw [eval_mul,eu,ev,e.resolve_left hz,Nat.cast_mul]⟩
    rw [eval_mul,sq]
    exact mul_le_mul bu bv ((pv 0).trans (pv.bound 0)) (by unfold M; positivity)
  obtain ⟨b,hb,hval⟩ := ht.2 k
  obtain ⟨x,hx,ex⟩ := hval u hu uok
  obtain ⟨y,hy,ey⟩ := hval v hv vok
  have construct : ∃ w, Chain w (i+k+1) ∧ (∀ j ≤ i+k, w j = b j) ∧
      (w (i+k+1) : ℤ) = z.eval (tower (h+k) : ℤ) := by
    unfold z
    split
    · obtain ⟨w,hw,hwb,ew⟩ := hb.append hx hy (.inl rfl)
      exact ⟨w,hw,hwb,by rw [ew,Nat.cast_add,ex,ey,eval_add]⟩
    obtain ⟨w,hw,hwb,ew⟩ := hb.append hx hy (.inr rfl)
    exact ⟨w,hw,hwb,by rw [ew,Nat.cast_mul,ex,ey,eval_mul]⟩
  obtain ⟨w,hw,hwb,ew⟩ := construct
  rw [show i+1+k = i+k+1 by omega]
  refine ⟨w,hw,fun l hl ok => ?_⟩
  by_cases hli : l ≤ i
  · obtain ⟨j,hj,ej⟩ := hval l hli ok
    exact ⟨j,by omega,by rw [hwb j hj,ej];simp [q,hli]⟩
  exact ⟨_,le_rfl,by rw [show l = i+1 by omega,last]; exact ew⟩

theorem Quiet.replay (hq : Quiet a r d c) (ha : Chain a r)
    (hd : d < c) (hc : c ≤ r) (he : a c = tower h ^ m) :
    ∃ p, Replay p a d c h r := by
  have aux (i : ℕ) (hi : c ≤ i) (hir : i ≤ r) : ∃ p, Replay p a d c h i := by
    induction i, hi using Nat.le_induction with
    | base => exact replay_start (ha.take hc) hd he
    | succ i hi ih =>
      obtain ⟨p,hp⟩ := ih (by omega)
      obtain ⟨u,hu,v,hv,ou,ov,e⟩ := hq.2 i hi hir
      exact replay_step hp hi hu hv ou ov e
  exact aux _ hc le_rfl

end AMC
