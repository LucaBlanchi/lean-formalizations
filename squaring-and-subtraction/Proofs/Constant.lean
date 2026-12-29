module

public import Proofs.Fast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recovering a constant term: pay for registers up to B and bound the growth due
to the omitted operations. Then evaluate the suffix modulo the last large power. -/
@[expose] public section
namespace AMC

variable {a b : ℕ → ℕ} {r c d j k i l B X : ℕ}

def Holds (b : ℕ → ℕ) (l n : ℕ) : Prop := ∃ i ≤ l, b i = n

theorem Holds.extend {p : ℕ → ℕ} {m n : ℕ} (h : Holds b l n) (hl : l ≤ m)
    (e : ∀ i ≤ l, p i = b i) : Holds p m n := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨i,hi.trans hl,(e _ hi).trans he⟩

theorem op_le {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (e : z = x + y ∨ z = x * y) : x ≤ z ∧ y ≤ z := by
  rcases e with rfl|rfl
  · omega
  exact ⟨Nat.le_mul_of_pos_right _ hy,Nat.le_mul_of_pos_left _ hx⟩

theorem Chain.prefix (h : Chain a r) (hd : d ≤ r) (hB : 2 ≤ B) :
    ∃ b l, l ≤ d ∧ Chain b l ∧
      (∀ j ≤ d, a j ≤ B → Holds b l (a j)) ∧ high a d ≤ B^(2^(d-l)) := by
  induction d with
  | zero =>
    exact ⟨fun _ => 1,0,le_rfl,⟨rfl,by simp⟩,
      by simp [Holds,h.1],by simpa [high,h.1] using hB⟩
  | succ d ih =>
    obtain ⟨b,l,hl,hb,hp,hu⟩ := ih (by omega)
    by_cases small : a (d+1) ≤ B
    · obtain ⟨j,hj,k,hk,e⟩ := h.2 d hd
      obtain ⟨lj,lk⟩ := op_le (h.pos (by omega : j ≤ r)) (h.pos (by omega : k ≤ r)) e
      obtain ⟨u,hu',eu⟩ := hp j hj (lj.trans small)
      obtain ⟨v,hv',ev⟩ := hp k hk (lk.trans small)
      obtain ⟨p,hp',ep,last⟩ := hb.append hu' hv'
        (show a (d+1) = b u + b v ∨ a (d+1) = b u * b v by rwa [eu,ev])
      refine ⟨p,l+1,by omega,hp',?_,?_⟩
      · intro w hw hle
        by_cases last' : w = d+1
        · exact ⟨_,le_rfl,by rw [last',last]⟩
        exact (hp w (by omega) hle).extend (by omega) ep
      · rw [high,Nat.succ_sub_succ_eq_sub]
        exact max_le hu (small.trans (Nat.le_self_pow (by positivity) _))
    refine ⟨b,l,by omega,hb,fun w hw hle => hp w ?_ hle,?_⟩
    · by_contra! hgt
      exact small ((show w = d+1 by omega) ▸ hle)
    rw [show d+1-l = d-l+1 by omega,pow_succ,pow_mul]
    exact (h.step hd).trans (Nat.pow_le_pow_left hu _)

theorem Chain.suffix (h : Chain a r) (hd : d ≤ r) :
    high a r ≤ (high a d)^(2^(r-d)) := by
  have aux (i : ℕ) (hi : d ≤ i) (hir : i ≤ r) : high a i ≤ high a d ^ (2^(i-d)) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      rw [show i+1-d = i-d+1 by omega,pow_succ,pow_mul]
      exact (h.step hir).trans (Nat.pow_le_pow_left (ih (by omega)) _)
  exact aux _ hd le_rfl

theorem Quiet.specialize (h : Quiet a r d c) (hc : c ≤ r)
    (hX : X = a c) (hsmall : (high a d)^(2^(r-c)) < X)
    (hb : Chain b l) (hp : ∀ j ≤ d, a j ≤ B → Holds b l (a j)) :
    ∃ p m, m ≤ l + (r-c) ∧ Chain p m ∧
      ∀ j ≤ r, (j ≤ d ∨ c ≤ j) → 0 < a j % X → a j % X ≤ B → Holds p m (a j % X) := by
  have hlo := high_two a d
  have hhigh : high a d < X := lt_of_le_of_lt (Nat.le_self_pow (by positivity) _) hsmall
  have aux (i : ℕ) (hi : c ≤ i) (hir : i ≤ r) :
      ∃ p m, m ≤ l + (i-c) ∧ Chain p m ∧
        ∀ j ≤ i, (j ≤ d ∨ c ≤ j) → 0 < a j % X → a j % X ≤ B → Holds p m (a j % X) := by
    induction i, hi using Nat.le_induction with
    | base =>
      refine ⟨b,l,by omega,hb,?_⟩
      intro j hj valid pos le
      rcases valid with hj'|hj'
      · have he := Nat.mod_eq_of_lt ((le_high hj').trans_lt hhigh)
        rw [he] at le ⊢
        exact hp j hj' le
      rw [show j = c by omega,hX,Nat.mod_self] at pos
      omega
    | succ i hi ih =>
      obtain ⟨p,m,hm,hp',hprev⟩ := ih (by omega)
      by_cases good : 0 < a (i+1) % X ∧ a (i+1) % X ≤ B
      · obtain ⟨j,hj,k,hk,vj,vk,e⟩ := h.2 i hi hir
        have bound (z : ℕ) (hz : z ≤ i) (vz : z ≤ d ∨ c ≤ z) :
            a z % X ≤ high a d ^ (2^(i-c)) := by
          rcases vz with hd'|hc'
          · exact (Nat.mod_le _ _).trans ((le_high hd').trans (Nat.le_self_pow (by positivity) _))
          have hq : Quiet a z d c := ⟨h.1,fun t ht ht' => h.2 t ht (by omega)⟩
          have he := (hq.thin hc').mod_le (by omega) 0
          rw [pow_one,pow_zero,mul_one,← hX] at he
          exact he.trans (Nat.pow_le_pow_right (by omega)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        have e' : a (i+1) % X = a j % X + a k % X ∨ a (i+1) % X = a j % X * (a k % X) := by
          have hu : (high a d ^ (2^(i-c)))^2 < X := by
            rw [← pow_mul,← pow_succ]
            exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega)
              (Nat.pow_le_pow_right (by decide) (by omega))) hsmall
          have b₁ := bound j hj vj
          have b₂ := bound k hk vk
          rcases e with e|e
          · have hl := hlo.trans (Nat.le_self_pow (by positivity : 2^(i-c) ≠ 0) _)
            exact .inl (by rw [e,Nat.add_mod,Nat.mod_eq_of_lt (by nlinarith :
              a j % X + a k % X < X)])
          · exact .inr (by rw [e,Nat.mul_mod,Nat.mod_eq_of_lt
              ((Nat.mul_le_mul b₁ b₂).trans_lt (by rwa [← sq]))])
        have emit : ∃ q n, m ≤ n ∧ n ≤ m+1 ∧ Chain q n ∧
            (∀ t ≤ m, q t = p t) ∧ Holds q n (a (i+1) % X) := by
          by_cases h₁ : a j % X = 0
          · have he : a (i+1) % X = a k % X := by rw [h₁,zero_add,zero_mul] at e'; omega
            rw [he] at good ⊢
            exact ⟨p,m,le_rfl,by omega,hp',fun _ _ => rfl,hprev k hk vk good.1 good.2⟩
          by_cases h₂ : a k % X = 0
          · have he : a (i+1) % X = a j % X := by rw [h₂,add_zero,mul_zero] at e'; omega
            rw [he] at good ⊢
            exact ⟨p,m,le_rfl,by omega,hp',fun _ _ => rfl,hprev j hj vj good.1 good.2⟩
          obtain ⟨lj,lk⟩ := op_le (Nat.pos_of_ne_zero h₁) (Nat.pos_of_ne_zero h₂) e'
          obtain ⟨u,hu,eu⟩ := hprev j hj vj (by omega) (lj.trans good.2)
          obtain ⟨v,hv,ev⟩ := hprev k hk vk (by omega) (lk.trans good.2)
          rw [← eu,← ev] at e'
          obtain ⟨q,hq,eq,last⟩ := hp'.append hu hv e'
          exact ⟨q,m+1,by omega,le_rfl,hq,eq,_,le_rfl,last⟩
        obtain ⟨q,n,hmn,hn,hq,eq,last⟩ := emit
        refine ⟨q,n,by omega,hq,?_⟩
        intro z hz vz pos le
        by_cases he : z = i+1
        · rwa [he]
        exact (hprev z (by omega) vz pos le).extend hmn eq
      refine ⟨p,m,by omega,hp',?_⟩
      intro z hz vz pos le
      by_cases he : z = i+1
      · subst z; exact (good ⟨pos,le⟩).elim
      exact hprev z (by omega) vz pos le
  exact aux _ hc le_rfl

end AMC
