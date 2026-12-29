module

public import Proofs.Many

/-! Stabilization for an arbitrary finite family of monic nonconstant
polynomials with nonnegative integer coefficients. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter Finset

def Builds (u : ℕ → ℕ) (m r : ℕ) := ∃ b, Chain b r ∧ ∀ j < m, Holds b r (u j)

def familyCost (u : ℕ → ℕ) (m : ℕ) : ℕ := by
  classical
  exact if h : ∃ r, Builds u m r then Nat.find h else 0

variable {m t B : ℕ} {u : ℕ → ℕ} {P : ℕ → ℤ[X]}

lemma build_budget (pos : ∀ i < m, 0 < u i) (h : ∀ i < m, Easy t B (u i)) :
    Builds u m (1+t+m*B) := by
  obtain ⟨b,hb,towerB⟩ := tower_chain t
  have hold (j : ℕ) (hj : j ≤ t) : Holds b (1+t) (tower j) := ⟨1+j,by omega,towerB _ hj⟩
  have hh : ∃ c r, r ≤ 1+t+m*B ∧ Chain c r ∧
      (∀ j ≤ t, Holds c r (tower j)) ∧ ∀ i < m, Holds c r (u i) := by
    induction m with
    | zero => exact ⟨b,1+t,by simp,hb,hold,by simp⟩
    | succ m ih =>
      obtain ⟨c,r,hr,hc,hct,out⟩ :=
        ih (fun i hi => pos i (by omega)) (fun i hi => h i (by omega))
      obtain ⟨d,l,e,lbound,hd,v,z⟩ := (h m (by omega)).pos (pos m (by omega)) c r hc hct
      refine ⟨d,l,by rw [Nat.succ_mul]; omega,hd,fun j hj => (hct j hj).extend e v,?_⟩
      intro i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|g
      · exact z
      exact (out i g).extend e v
  obtain ⟨c,r,hr,hc,_,out⟩ := hh
  have pad (s : ℕ) (hs : r ≤ s) : Builds u m s := by
    induction s,hs using Nat.le_induction with
    | base => exact ⟨c,hc,out⟩
    | succ s hs ih =>
      obtain ⟨x,hx,hxo⟩ := ih
      obtain ⟨y,hy,eq,_⟩ := hx.append (le_refl s) (Nat.zero_le _) (.inr rfl)
      exact ⟨y,hy,fun i hi => (hxo i hi).extend (by omega) eq⟩
  exact pad _ hr

lemma Builds.le {r : ℕ} (h : Builds u m r) : familyCost u m ≤ r := by
  classical
  have ex : ∃ r, Builds u m r := ⟨_,h⟩
  rw [familyCost,dite_eq_left ex]
  exact Nat.find_min' ex h

lemma builds_optimal (pos : ∀ i < m, 0 < u i) : Builds u m (familyCost u m) := by
  classical
  have ex : ∃ r, Builds u m r :=
    ⟨_,build_budget (B:=(range m).sup u) (t:=0) pos
      (fun i hi => (Easy.nat _ _).mono le_rfl (le_sup (mem_range.mpr hi)))⟩
  rw [familyCost,dite_eq_left ex]
  exact Nat.find_spec ex

lemma largest_last {r : ℕ} (pos : ∀ i < m, 0 < u i) (hm : 0 < m)
    (bound : familyCost u m ≤ r) :
    ∃ j : Fin m, ∃ c, Chain c r ∧ c r = u j ∧ ∀ i < m, Holds c r (u i) := by
  obtain ⟨j,hj,e⟩ := exists_mem_eq_sup _ (nonempty_range_iff.mpr hm.ne') u
  have pad : Builds u m r := by
    induction r,bound using Nat.le_induction with
    | base => exact builds_optimal pos
    | succ s hs ih =>
      obtain ⟨x,hx,hxo⟩ := ih
      obtain ⟨y,hy,eq,_⟩ := hx.append (le_refl s) (Nat.zero_le _) (.inr rfl)
      exact ⟨y,hy,fun i hi => (hxo i hi).extend (by omega) eq⟩
  obtain ⟨x,hx,hxo⟩ := pad
  obtain ⟨c,hc,last,out⟩ := sorted hx (hxo j (mem_range.mp hj))
  exact ⟨⟨j,mem_range.mp hj⟩,c,hc,last,fun i hi =>
    out _ ((le_sup (f:=u) (mem_range.mpr hi)).trans e.le) (hxo i hi)⟩

def Nice (W : ℤ[X]) := W.Monic ∧ 0 < W.natDegree ∧ Pos W

lemma Nice.bound {W : ℤ[X]} (h : Nice W) (t : ℕ) :
    tower t ≤ input W t ∧ (input W t:ℤ) = W.eval (tower t:ℤ) :=
  stage_bound h.1 h.2.1 h.2.2 t

lemma Nice.pos {W : ℤ[X]} (h : Nice W) (t : ℕ) : 0 < input W t :=
  lt_of_lt_of_le (by have := tower_big t; omega) (h.bound t).1

lemma family_pump (hm : 0 < m) (ok : ∀ j < m, Nice (P j)) (B : ℕ)
    (hf : ∃ᶠ t : ℕ in atTop, familyCost (fun j => input (P j) t) m ≤ t+B) :
    ∀ᶠ t : ℕ in atTop, familyCost (fun j => input (P j) t) m ≤ t+B := by
  let L := (range m).sup fun j => weight (P j)
  let marks (b : ℕ → ℕ) (t : ℕ) := ∀ j < m, Holds b (t+B) (input (P j) t)
  have ex : ∃ᶠ t : ℕ in atTop, ∃ l : Fin m, ∃ b, Chain b (t+B) ∧
      b (t+B) = input (P l) t ∧ marks b t :=
    hf.mono fun t ht => largest_last (fun j hj => (ok j hj).pos t) hm ht
  obtain ⟨l,freq⟩ := frequently_exists.mp ex
  obtain ⟨hp,dp,_⟩ := ok l l.isLt
  obtain ⟨t,d,c,b,h,k,ht,hd,hc,hb,_,hq,he,hht,hl,gap,ct,out,_⟩ :=
    general_family marks (L+3) dp freq ((poly_bounds hp dp).mono fun _ h => h.2)
  obtain ⟨Q,hQ,hstretch⟩ := hq.replay hb (by omega) hc he
  have evaluate (j : ℕ) (hj : j < m) :
      ∃ i ≤ t+B, c ≤ i ∧ expand ℤ (2^(t-h)) (P j) = Q i := by
    obtain ⟨i,hi,ei⟩ := out j hj
    obtain ⟨low,eq⟩ := (ok j hj).bound t
    have large : c ≤ i := by
      by_contra! less
      have up : tower t ≤ tower i :=
        (low.trans ei.ge).trans ((le_high le_rfl).trans (hb.size hi))
      have := tower_le.mp up
      omega
    obtain ⟨qpos,qlow,eval⟩ := hQ i hi (.inr large)
    have hw : weight (P j) ≤ L := le_sup (f:=fun i => weight (P i)) (mem_range.mpr hj)
    have small := stretch_size hb hd hc gap (show weight (P j)+3 ≤ h by omega)
    have ev : (P j).eval ((tower h:ℤ)^(2^(t-h))) = (Q i).eval (tower h:ℤ) := by
      rw [eval,ei,←Nat.cast_pow,←tower_add,Nat.add_sub_of_le hht,eq]
    have qle : (Q i).eval 1 ≤ ((high b d)^(2^(t+B-c)) : ℕ) := by
      refine qlow.trans ?_
      exact_mod_cast Nat.pow_le_pow_right (by have := high_two b d; omega)
        (Nat.pow_le_pow_right (by decide) (by omega : i-c ≤ t+B-c))
    exact ⟨i,hi,large,(expand_match (by positivity) small qpos qle ev).1⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨z,hz,replay⟩ := hstretch u
  suffices hh : Builds (fun i => input (P i) (t+u)) m (t+B+u) by
    exact hh.le.trans (by omega)
  refine ⟨z,hz,?_⟩
  intro j hj
  obtain ⟨i,hi,large,eq⟩ := evaluate j hj
  obtain ⟨l,hl,e⟩ := replay i hi (.inr large)
  rw [←eq,expand_eval,←Nat.cast_pow,←tower_add,
    show h+u+(t-h)=t+u by omega,← ((ok j hj).bound (t+u)).2] at e
  exact ⟨l,hl,by exact_mod_cast e⟩

lemma stabilize_family (hm : 0 < m) (ok : ∀ j < m, Nice (P j)) :
    ∃ B, ∀ᶠ t : ℕ in atTop, familyCost (fun j => input (P j) t) m = t+B := by
  classical
  have large (t : ℕ) : t ≤ familyCost (fun j => input (P j) t) m := by
    obtain ⟨b,hb,out⟩ := builds_optimal (u:=fun j => input (P j) t) (m:=m)
      (fun i hi => (ok i hi).pos t)
    obtain ⟨i,hi,e⟩ := out 0 hm
    exact tower_le.mp ((((ok 0 hm).bound t).1.trans e.ge).trans
      ((le_high le_rfl).trans ((hb.size hi).trans (tower_mono hi))))
  let prop (B : ℕ) := ∃ᶠ t : ℕ in atTop, familyCost (fun j => input (P j) t) m ≤ t+B
  have ex : ∃ B, prop B := by
    obtain ⟨K,hK⟩ := uniform_budget id (range m)
      (fun j t => (P j).eval (tower t:ℤ)) (fun j hj => eval_pos_mem id (ok j (mem_range.mp hj)).2.2)
    refine ⟨1+m*K,(Eventually.of_forall ?_).frequently⟩
    intro t
    have bound : Builds (fun j => input (P j) t) m (1+t+m*K) := by
      apply build_budget (fun j hj => (ok j hj).pos t)
      intro i hi
      rw [((ok i hi).bound t).2]
      exact hK t i (mem_range.mpr hi)
    exact bound.le.trans (by omega)
  let B := Nat.find ex
  have upper := family_pump hm ok B (Nat.find_spec ex)
  refine ⟨B,?_⟩
  by_cases z : B = 0
  · filter_upwards [upper] with t ht
    have := large t
    omega
  have bound : ¬ prop (B-1) := Nat.find_min ex (show B-1 < B by omega)
  have lower : ∀ᶠ t : ℕ in atTop, t+(B-1) < familyCost (fun j => input (P j) t) m := by
    by_contra ht
    apply bound
    unfold prop; rw [frequently_atTop]
    simpa using ht
  filter_upwards [lower,upper] with t ht hl
  omega

end PolyPowers
