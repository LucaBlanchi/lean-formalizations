module

public import Proofs.Interval

/-! Qualitative comparison of a polynomial value with its input. The first
criterion uses the monic coefficient test. In the reverse direction the
interval construction works with arbitrary positive leading coefficient. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

def Given (n x r : ℕ) := ∃ a : ℕ → ℕ, Chain a r ∧ Holds a r x ∧ Holds a r n

lemma increment {n x r : ℕ} (h : Given n x r) (k : ℕ) : Given n (x+k) (r+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨a,ha,⟨j,hj,e⟩,hold⟩ := ih
    obtain ⟨b,hb,hc,eq⟩ := ha.append hj (Nat.zero_le _) (.inl rfl)
    exact ⟨b,hb,⟨_,le_rfl,by rw [←Nat.add_assoc,eq,e,ha.1]; omega⟩,hold.extend (by omega) hc⟩

lemma product_step {n x r : ℕ} (h : Given n x r) : Given n (n*x) (r+1) := by
  obtain ⟨a,ha,⟨j,hj,e⟩,k,hk,y⟩ := h
  obtain ⟨b,hb,hc,eq⟩ := ha.append hk hj (.inr rfl)
  exact ⟨b,hb,⟨_,le_rfl,by rw [eq,e,y]⟩,⟨k,by omega,(hc k hk).trans y⟩⟩

lemma horner {f : ℤ[X]} (lead : 0 < f.leadingCoeff) (pos : Pos f) :
    ∃ B, ∀ n : ℕ, 0 < n → ∃ x : ℕ, (x:ℤ) = f.eval (n:ℤ) ∧ Given n x (length n+B) := by
  induction hd : f.natDegree generalizing f with
  | zero =>
    have h : 0 < f.coeff 0 := by simpa only [leadingCoeff,hd] using lead
    refine ⟨(f.coeff 0).toNat-1,fun n hn => ⟨(f.coeff 0).toNat,?_,?_⟩⟩
    · conv_rhs => rw [eq_C_of_natDegree_eq_zero hd,eval_C]
      exact Int.toNat_of_nonneg h.le
    obtain ⟨a,ha,e⟩ := minimal hn
    have q : Given n 1 (length n) := ⟨a,ha,⟨0,by omega,ha.1⟩,⟨_,le_rfl,e⟩⟩
    simpa [show 1+((f.coeff 0).toNat-1) = (f.coeff 0).toNat by omega] using
      increment q ((f.coeff 0).toNat-1)
  | succ d ih =>
    have e : f.divX.natDegree = d := by rw [natDegree_divX_eq_natDegree_tsub_one,hd];rfl
    have l : 0 < f.divX.leadingCoeff := by
      rw [leadingCoeff,e,coeff_divX,←hd]; exact lead
    obtain ⟨B,hB⟩ := ih l (fun i => by rw [coeff_divX];exact pos _) e
    refine ⟨B+1+(f.coeff 0).toNat,fun n hn => ?_⟩
    obtain ⟨x,xe,hx⟩ := hB n hn
    refine ⟨n*x+(f.coeff 0).toNat,?_,?_⟩
    · conv_rhs => rw [←X_mul_divX_add f]
      rw [eval_add,eval_mul,eval_C,eval_X,Nat.cast_add,Nat.cast_mul,xe,Int.toNat_of_nonneg (pos 0)]
    simpa only [add_assoc] using increment (product_step hx) (f.coeff 0).toNat

lemma forwards {f : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree) :
    (∃ B, ∀ n : ℕ, 0 < n → 0 < f.eval (n:ℤ) → length (f.eval (n:ℤ)).toNat ≤ length n+B) ↔ Pos f := by
  constructor
  · rintro ⟨B,hB⟩
    by_contra bad
    obtain ⟨t,ht,ep,_⟩ := ((reject hm hd bad (B+1)).and (poly_bounds hm hd)).exists
    obtain ⟨a,ha,ea⟩ := tower_chain t
    have reach : Reaches (tower t) (1+t) := ⟨a,ha,ea _ le_rfl⟩
    have le : length (input f t) ≤ length (tower t)+B :=
      hB _ (by have := tower_big t; omega) ep
    have := reach.le
    omega
  intro hf
  obtain ⟨B,hB⟩ := horner (by rw [hm.leadingCoeff];decide) hf
  refine ⟨B,fun n hn _ => ?_⟩
  obtain ⟨x,eq,a,ha,⟨i,hi,e⟩,_⟩ := hB n hn
  rw [←eq,Int.toNat_natCast]
  exact (Reaches.le (n:=x) ⟨a,ha.take hi,e⟩).trans hi

lemma backwards {f : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree) :
    (∃ B, ∀ n : ℕ, 0 < n → 0 < f.eval (n:ℤ) → length n ≤ length (f.eval (n:ℤ)).toNat+B) ↔
      ∃ c : ℕ, f = X - C (c:ℤ) := by
  constructor
  · rintro ⟨B,hB⟩
    by_cases deg : 2 ≤ f.natDegree
    · obtain ⟨P,_,_,hp⟩ := intervals {f} (by simp [deg,hm.leadingCoeff]) 0
      obtain ⟨t,ht,tn,b,l,hb,out⟩ := ((eventually_gt_atTop 0).and (hp B)).exists
      obtain ⟨gap,all⟩ := out 0 le_rfl
      obtain ⟨i,hi,e⟩ := all f (mem_singleton_self _)
      simp only [add_zero,Nat.cast_zero] at e gap
      have le := hB (input P t) (by omega) (by rw [←e];exact_mod_cast hb.pos hi)
      rw [←e,Int.toNat_natCast] at le
      have bound : length (b i) ≤ l :=
        (Reaches.le ⟨b,hb.take hi,rfl⟩).trans hi
      omega
    have linear := hm.eq_X_add_C (by omega)
    have h : f.coeff 0 ≤ 0 := by
      by_contra! h
      let g : ℤ[X] := X + C (-f.coeff 0)
      have mg : g.Monic := monic_X_add_C _
      have dg : 0 < g.natDegree := by rw [show g = _ from rfl,natDegree_X_add_C];decide
      have bad : ¬ Pos g := by
        intro hg
        have := hg 0
        rw [show g = _ from rfl,coeff_add,coeff_X_zero,coeff_C_zero,zero_add] at this
        omega
      obtain ⟨t,ht,ep,_⟩ := ((reject mg dg bad (B+1)).and (poly_bounds mg dg)).exists
      have ee : f.eval (input g t:ℤ) = tower t := by
        conv_lhs => rw [linear]
        rw [eval_add,eval_X,eval_C,input,Int.toNat_of_nonneg ep.le]
        simp [g]
      obtain ⟨a,ha,ea⟩ := tower_chain t
      have reach : Reaches (tower t) (1+t) := ⟨a,ha,ea _ le_rfl⟩
      have le := hB (input g t) (by unfold input;omega) (by rw [ee];have := tower_big t;omega)
      rw [ee,Int.toNat_natCast] at le
      have := reach.le
      omega
    refine ⟨(-f.coeff 0).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -f.coeff 0),map_neg,sub_neg_eq_add]
    exact linear
  rintro ⟨c,rfl⟩
  refine ⟨c,fun n _ h => ?_⟩
  rw [eval_sub,eval_X,eval_C] at h ⊢
  let m := ((n:ℤ)-c).toNat
  have hn : m+c = n := by unfold m; omega
  obtain ⟨a,ha,e⟩ := minimal (show 0 < m by unfold m; omega)
  have st : Given m m (length m) := ⟨a,ha,⟨_,le_rfl,e⟩,⟨_,le_rfl,e⟩⟩
  obtain ⟨b,hb,⟨i,hi,eq⟩,_⟩ := increment st c
  exact (Reaches.le ⟨b,hb.take hi,eq.trans hn⟩).trans hi

end PolyPowers
