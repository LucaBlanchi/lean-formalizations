module

public import Proofs.Chain
import Mathlib.Tactic.Ring

/-! The two schedules for each factor in Section 2. -/
@[expose] public section
namespace ChainLengths

variable {a : ℕ → ℕ} {n i j : ℕ}

/-- A block of doublings followed by an addition from an old index. -/
theorem Chain.insertDigit (h : Chain a n) (hi : i≤n) (k : ℕ) :
    ∃ b, Chain b (n+k+1) ∧ (∀ j ≤ n,b j=a j) ∧ b (n+k+1) = 2^k*a n+a i := by
  obtain ⟨b,hb,hba,he⟩ := h.doubles k
  obtain ⟨c,hc,hcb,hf⟩ := hb.append le_rfl (hi.trans (Nat.le_add_right n k))
  exact ⟨c,hc,fun j hj => (hcb _ (by omega)).trans (hba _ hj),by rw [hf,he,hba _ hi]⟩

theorem powers (p : ℕ) : Chain (fun i => 2^i) p := by
  refine ⟨rfl,fun j _ => ⟨j,le_rfl,j,le_rfl,?_⟩⟩
  dsimp;rw [pow_succ];ring

/-- In terms of the manuscript's p,q,r,t take P=p−1, Q=q−1,
R=r−p−q+1, T=t−q−r+1. -/
def factor (P Q R T : ℕ) : ℕ :=
  let c := 2^P+1
  2^(P+T)*(2^Q*(2^R*(2^Q*(c+2^P)+c)+1)+1)+c

theorem first_chain (P Q R T : ℕ) :
    Reaches (factor P Q R T) (2*P+2*Q+R+T+1+5) := by
  obtain ⟨a,ha,ha',ea⟩ := (powers P).append le_rfl (Nat.zero_le _)
  obtain ⟨b,hb,hb',eb⟩ := ha.append le_rfl (Nat.le_succ P)
  obtain ⟨c,hc,hc',ec⟩ := hb.insertDigit (Nat.le_succ _) Q
  obtain ⟨d,hd,hd',ed⟩ := hc.insertDigit (Nat.zero_le _) R
  obtain ⟨e,he,he',ee⟩ := hd.insertDigit (Nat.zero_le _) Q
  obtain ⟨f,hf,_,ef⟩ := he.insertDigit (show P+1≤_ by omega) (P+T)
  have hec := he' (P+1) (by omega)
  rw [hd' _ (by omega),hc' _ (by omega),hb' _ le_rfl,ea] at hec
  rw [ha' _ le_rfl,ea] at eb
  rw [eb,hb' _ le_rfl,ea] at ec
  rw [ec,hc.1] at ed
  rw [ed,hd.1] at ee
  rw [ee,hec] at ef
  rw [show 2*P+2*Q+R+T+1+5=P+1+1+Q+1+R+1+Q+1+(P+T)+1 by omega]
  exact ⟨f,hf,ef⟩

theorem second_chain (P Q R T : ℕ) :
    Reaches (2^(Q+R)*factor P Q R T) (2*P+2*Q+R+T+1+(Q+R)+4) := by
  let k := P+Q+R
  obtain ⟨a,ha,ha',ea⟩ := (powers k).append le_rfl (show Q+R ≤ k by unfold k;omega)
  obtain ⟨b,hb,hb',eb⟩ := ha.append le_rfl (Nat.zero_le _)
  obtain ⟨c,hc,hc',ec⟩ := hb.append le_rfl (show k≤_ by omega)
  obtain ⟨d,hd,hd',ed⟩ := hc.insertDigit (Nat.le_succ _) Q
  obtain ⟨e,he,_,ee⟩ := hd.insertDigit (show k+1≤_ by omega) (P+Q+R+T)
  rw [ea,ha.1] at eb
  rw [eb,hb' _ (by omega),ha' _ le_rfl] at ec
  rw [ec,hc' _ le_rfl,eb] at ed
  rw [ed,hd' _ (by omega),hc' _ (by omega),hb' _ le_rfl,ea] at ee
  rw [show 2*P+2*Q+R+T+1+(Q+R)+4=k+1+1+1+Q+1+(P+Q+R+T)+1 by unfold k;omega]
  refine ⟨e,he,ee.trans ?_⟩
  simp only [k,factor,pow_add];ring

theorem Reaches.product {u v r s : ℕ} (h : Reaches u r) (g : Reaches v s) :
    Reaches (u*v) (r+s) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := g
  let c (i : ℕ) := if i≤r then a i else u*b (i-r)
  have old (j : ℕ) (hj : j≤r) : c j = a j := ite_eq_left hj
  have new (j : ℕ) : c (r+j)=u*b j := by
    cases j with
    | zero => simp [old,ea,hb.1]
    | succ j => simp [c]
  refine ⟨c,⟨(old 0 (Nat.zero_le _)).trans ha.1,?_⟩,by rw [new,eb]⟩
  intro i hi
  by_cases e : i<r
  · obtain ⟨j,hj,k,hk,eq⟩ := ha.2 i e
    exact ⟨j,hj,k,hk,by rw [old _ e,eq,old _ (by omega),old _ (by omega)]⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
  obtain ⟨j,hj,k,hk,eq⟩ := hb.2 l (by omega)
  exact ⟨r+j,by omega,r+k,by omega,by rw [Nat.add_assoc,new,new,new,eq,mul_add]⟩

def value (x : ℕ × ℕ × ℕ × ℕ) := factor x.1 x.2.1 x.2.2.1 x.2.2.2
def bits (x : ℕ × ℕ × ℕ × ℕ) := 2*x.1+2*x.2.1+x.2.2.1+x.2.2.2+1
def lag (x : ℕ × ℕ × ℕ × ℕ) := x.2.1+x.2.2.1

theorem schedules (L : List (ℕ × ℕ × ℕ × ℕ)) (D : List ℕ) :
    let n := (L.map value).prod * (D.map (fun d => 2^d+1)).prod
    let m := (L.map bits).sum + D.sum
    let H := (L.map lag).sum
    let d := 4*L.length + D.length
    Reaches n (m+d+L.length) ∧ Reaches (2^H*n) (m+H+d) := by
  dsimp only
  induction L with
  | nil =>
    simp only [List.map_nil,List.prod_nil,List.sum_nil,List.length_nil,mul_zero,one_mul,
      pow_zero,zero_add,add_zero,and_self]
    induction D with
    | nil => exact ⟨_,powers 0,rfl⟩
    | cons d D ih =>
      have h : Reaches (2^d+1) (d+1) := by
        obtain ⟨a,ha,_,e⟩ := (powers d).append le_rfl (Nat.zero_le _)
        exact ⟨a,ha,e⟩
      simp only [List.map_cons,List.prod_cons,List.sum_cons,List.length_cons]
      rw [show d+D.sum+(D.length+1)=d+1+(D.sum+D.length) by omega]
      exact h.product ih
  | cons x L ih =>
    have h₁ : Reaches (value x) (bits x+5) := first_chain _ _ _ _
    have h₂ : Reaches (2^(lag x)*value x) (bits x+lag x+4) := second_chain _ _ _ _
    simp only [List.map_cons,List.prod_cons,List.sum_cons,List.length_cons]
    constructor
    · convert h₁.product ih.1 using 1 <;> ring
    · rw [pow_add]
      convert h₂.product ih.2 using 1 <;> ring

end ChainLengths
