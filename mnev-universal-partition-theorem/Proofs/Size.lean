module

public import Proofs.Circuit
public import Mathlib.Data.Nat.Size

@[expose] public noncomputable section

namespace Mnev
variable {N K : Type}

/-- Straight-line computation over integer polynomials. Previously computed
registers remain available for arbitrary reuse. A literal costs its binary
length plus a sign bit. The input and output lists are charged separately. -/
inductive StraightLine (N : Type) : Set (MvPolynomial N ℤ) → ℕ → Prop
  | start : StraightLine N (Set.range MvPolynomial.X) 0
  | literal {S l} (h : StraightLine N S l) (n : ℤ) :
      StraightLine N (insert (MvPolynomial.C n) S) (l + n.natAbs.size + 1)
  | add {S l p q} (h : StraightLine N S l) (hp : p ∈ S) (hq : q ∈ S) :
      StraightLine N (insert (p + q) S) (l + 1)
  | sub {S l p q} (h : StraightLine N S l) (hp : p ∈ S) (hq : q ∈ S) :
      StraightLine N (insert (p - q) S) (l + 1)
  | mul {S l p q} (h : StraightLine N S l) (hp : p ∈ S) (hq : q ∈ S) :
      StraightLine N (insert (p * q) S) (l + 1)

def Computes (f : K → MvPolynomial N ℤ) (l : ℕ) :=
  ∃ S, StraightLine N S l ∧ ∀ k, f k ∈ S

lemma StraightLine.input {S l} (h : StraightLine N S l) (i : N) : MvPolynomial.X i ∈ S := by
  induction h with
  | start => exact ⟨i,rfl⟩
  | literal _ _ ih | add _ _ _ ih | sub _ _ _ ih | mul _ _ _ ih => exact .inr ih

lemma StraightLine.append (p : MvPolynomial N ℤ) {S l} (h : StraightLine N S l) :
    ∃ T m, StraightLine N T m ∧ S ⊆ T ∧ p ∈ T := by
  induction p using MvPolynomial.induction_on generalizing S l with
  | C n => exact ⟨_,_,h.literal n,Set.subset_insert _ _,Set.mem_insert _ _⟩
  | add p q hp hq =>
    obtain ⟨U,_,hu,su,pu⟩ := hp h
    obtain ⟨V,_,hv,uv,qv⟩ := hq hu
    exact ⟨_,_,hv.add (uv pu) qv,(su.trans uv).trans (Set.subset_insert _ _),Set.mem_insert _ _⟩
  | mul_X p i hp =>
    obtain ⟨U,_,hu,su,pu⟩ := hp h
    exact ⟨_,_,hu.mul pu (hu.input i),su.trans (Set.subset_insert _ _),Set.mem_insert _ _⟩

lemma available [Fintype K] (f : K → MvPolynomial N ℤ) : ∃ l, Computes f l := by
  classical
  suffices ∀ I : Finset K, ∃ l S, StraightLine N S l ∧ ∀ k ∈ I, f k ∈ S by
    obtain ⟨l,S,h,e⟩ := this Finset.univ
    exact ⟨l,S,h,fun k => e k (Finset.mem_univ _)⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨_,_,.start,by simp⟩
  | insert i I _ ih =>
    obtain ⟨_,S,h,e⟩ := ih
    obtain ⟨T,m,t,st,p⟩ := h.append (f i)
    refine ⟨m,T,t,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact p
    exact st (e _ hk)

namespace Expr

open scoped Classical

structure Ready (S : Finset (Expr N)) : Prop where
  two_mem : two ∈ S
  three_mem : three ∈ S
  inputs : ∀ i t, input i t ∈ S
  closed : ∀ {e}, e ∈ S → terms e ⊆ S

variable {S T : Finset (Expr N)} {a b : Expr N}

lemma Ready.extend (h : Ready S) (e : Expr N) (he : terms e ⊆ insert e (S : Set (Expr N))) :
    Ready (insert e S) := by
  refine ⟨Finset.mem_insert_of_mem h.two_mem,Finset.mem_insert_of_mem h.three_mem,
    fun i t => Finset.mem_insert_of_mem (h.inputs i t),?_⟩
  intro d hd
  rw [Finset.coe_insert]
  rcases Finset.mem_insert.mp hd with rfl|hs
  · exact he
  exact (h.closed hs).trans (Set.subset_insert _ _)

lemma Ready.plus (h : Ready S) (ha : a ∈ S) (hb : b ∈ S) :
    Ready (insert (add a b) S) := by
  apply h.extend
  rw [terms]
  exact Set.insert_subset_insert (Set.union_subset (h.closed ha) (h.closed hb))

lemma Ready.times (h : Ready S) (ha : a ∈ S) (hb : b ∈ S) :
    Ready (insert (mul a b) S) := by
  apply h.extend
  rw [terms]
  exact Set.insert_subset_insert (Set.union_subset (h.closed ha) (h.closed hb))

abbrev Target (N : Type) := (N → Bool → ℝ) → ℝ

def Represents (S : Finset (Expr N)) (f : Target N) :=
  ∃ a ∈ S, ∃ b ∈ S, ∀ x, eval x a - eval x b = f x

def Cost (S : Finset (Expr N)) (l : ℕ) (f : Target N) :=
  ∃ T, Ready T ∧ S ⊆ T ∧ T.card ≤ S.card + l ∧ Represents T f

variable {f g : Target N}

lemma Represents.mono (h : Represents S f) (st : S ⊆ T) : Represents T f := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  exact ⟨a,st ha,b,st hb,e⟩

lemma Represents.neg (h : Represents S f) : Represents S (fun x => -f x) := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  exact ⟨b,hb,a,ha,fun x => by simp only [← e,neg_sub]⟩

lemma Ready.sum (r : Ready S) (h : Represents S f) (k : Represents S g) :
    Cost S 2 (fun x => f x + g x) := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  obtain ⟨c,hc,d,hd,w⟩ := k
  let U := insert (add a c) S
  let T := insert (add b d) U
  have su : S ⊆ U := Finset.subset_insert _ _
  have ut : U ⊆ T := Finset.subset_insert _ _
  refine ⟨T,(r.plus ha hc).plus (su hb) (su hd),su.trans ut,?_,
    add a c,ut (Finset.mem_insert_self _ _),add b d,Finset.mem_insert_self _ _,fun x => ?_⟩
  · have u : U.card ≤ S.card + 1 := Finset.card_insert_le _ _
    have t : T.card ≤ U.card + 1 := Finset.card_insert_le _ _
    omega
  simp only [eval,← e,← w]; ring

lemma Ready.product (r : Ready S) (h : Represents S f) (k : Represents S g) :
    Cost S 6 (fun x => f x * g x) := by
  obtain ⟨a,ha,b,hb,e⟩ := h
  obtain ⟨c,hc,d,hd,w⟩ := k
  let U := insert (mul a c) S
  let V := insert (mul b d) U
  let W := insert (mul a d) V
  let Z := insert (mul b c) W
  let P := insert (add (mul a c) (mul b d)) Z
  let T := insert (add (mul a d) (mul b c)) P
  have su : S ⊆ U := Finset.subset_insert _ _
  have uv : U ⊆ V := Finset.subset_insert _ _
  have vw : V ⊆ W := Finset.subset_insert _ _
  have wz : W ⊆ Z := Finset.subset_insert _ _
  have zp : Z ⊆ P := Finset.subset_insert _ _
  have pt : P ⊆ T := Finset.subset_insert _ _
  have v := (r.times ha hc).times (su hb) (su hd)
  have sw := su.trans uv
  have z : Ready Z := (v.times (sw ha) (sw hd)).times (vw (sw hb)) (vw (sw hc))
  have p : Ready P := z.plus (wz (vw (uv (Finset.mem_insert_self _ _))))
    (wz (vw (Finset.mem_insert_self _ _)))
  have t : Ready T := p.plus (zp (wz (Finset.mem_insert_self _ _)))
    (zp (Finset.mem_insert_self _ _))
  refine ⟨T,t,((((sw.trans vw).trans wz).trans zp).trans pt),?_,
    _,pt (Finset.mem_insert_self _ _),_,Finset.mem_insert_self _ _,fun x => ?_⟩
  · have h₁ : U.card ≤ S.card + 1 := Finset.card_insert_le _ _
    have h₂ : V.card ≤ U.card + 1 := Finset.card_insert_le _ _
    have h₃ : W.card ≤ V.card + 1 := Finset.card_insert_le _ _
    have h₄ : Z.card ≤ W.card + 1 := Finset.card_insert_le _ _
    have h₅ : P.card ≤ Z.card + 1 := Finset.card_insert_le _ _
    have h₆ : T.card ≤ P.card + 1 := Finset.card_insert_le _ _
    omega
  simp only [eval,← e,← w]; ring

lemma Ready.binary (r : Ready S) (n : ℕ) : Cost S (4*n.size) (fun _ => n) := by
  have zero : Represents S (fun _ => 0) := ⟨two,r.two_mem,two,r.two_mem,by simp⟩
  induction n using Nat.binaryRec with
  | zero => exact ⟨S,r,Finset.Subset.refl _,by omega,by simpa using zero⟩
  | bit b n ih =>
    by_cases h : Nat.bit b n = 0
    · rw [h]; exact ⟨S,r,Finset.Subset.refl _,by omega,by simpa using zero⟩
    rw [Nat.size_bit h]
    obtain ⟨U,u,su,cu,p⟩ := ih
    obtain ⟨V,v,uv,cv,d⟩ := u.sum p p
    have one : Represents V (fun _ => 1) :=
      ⟨three,v.three_mem,two,v.two_mem,fun x => by norm_num [eval]⟩
    cases b
    · refine ⟨V,v,su.trans uv,by omega,?_⟩
      convert d using 1
      funext x; simp [Nat.bit_val,two_mul]
    obtain ⟨T,t,vt,ct,q⟩ := v.sum d one
    refine ⟨T,t,(su.trans uv).trans vt,by omega,?_⟩
    convert q using 1
    funext x; simp [Nat.bit_val,two_mul]

lemma Ready.signed (r : Ready S) (n : ℤ) : Cost S (4*n.natAbs.size) (fun _ => n) := by
  obtain ⟨T,t,st,ct,p⟩ := r.binary n.natAbs
  refine ⟨T,t,st,ct,?_⟩
  rcases le_total 0 n with h|h
  · simpa [abs_of_nonneg h] using p
  simpa [abs_of_nonpos h] using p.neg

def result (p : MvPolynomial N ℤ) : Target N :=
  fun x => value p (fun i => x i true - x i false)

def Carries (P : Set (MvPolynomial N ℤ)) (l : ℕ) [Fintype N] :=
  ∃ S : Finset (Expr N), Ready S ∧ S.card ≤ 2 * Fintype.card N + 2 + 6*l ∧
    ∀ p ∈ P, Represents S (result p)

variable [Fintype N]

lemma extend_bank {P : Set (MvPolynomial N ℤ)} {l d k : ℕ} (p : MvPolynomial N ℤ)
    (bound : k ≤ 6*d) (card : S.card ≤ 2 * Fintype.card N + 2 + 6*l)
    (saved : ∀ q ∈ P, Represents S (result q))
    (cost : Cost S k (result p)) : Carries (insert p P) (l+d) := by
  obtain ⟨T,t,st,ct,h⟩ := cost
  refine ⟨T,t,by omega,?_⟩
  rintro q (rfl|hq)
  · exact h
  exact (saved q hq).mono st

lemma initial : Carries (Set.range MvPolynomial.X : Set (MvPolynomial N ℤ)) 0 := by
  let U := Finset.univ.image (fun z : N × Bool => input z.1 z.2)
  let S := insert two (insert three U)
  have h (i : N) (t : Bool) : input i t ∈ S := by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i,t),Finset.mem_univ _,rfl⟩))
  refine ⟨S,⟨by simp [S],by simp [S],h,?_⟩,?_,?_⟩
  · intro e he
    have mem : {e} ⊆ (S : Set (Expr N)) := Set.singleton_subset_iff.mpr he
    simp only [S,U,Finset.mem_insert,Finset.mem_image] at he
    rcases he with rfl|rfl|⟨⟨i,t⟩,_,rfl⟩ <;> simpa only [terms] using mem
  · have card : U.card ≤ Fintype.card N * 2 := by
      simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_bool] using
        (Finset.card_image_le (s := Finset.univ) (f := fun z : N × Bool => input z.1 z.2))
    have c := Finset.card_insert_le (three : Expr N) U
    have d : S.card ≤ (insert three U).card + 1 := Finset.card_insert_le _ _
    omega
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,h i true,_,h i false,fun x => by simp [result,eval,value]⟩

lemma simulate {P : Set (MvPolynomial N ℤ)} {l : ℕ} (h : StraightLine N P l) :
    Carries P l := by
  induction h with
  | start => exact initial
  | literal h n ih =>
    obtain ⟨S,r,card,saved⟩ := ih
    rw [Nat.add_assoc]
    apply extend_bank _ (show 4*n.natAbs.size ≤ 6*(n.natAbs.size+1) by omega) card saved
    convert r.signed n using 1
    funext x; simp only [result,value,MvPolynomial.eval₂_C,Int.coe_castRingHom]
  | add h hp hq ih =>
    obtain ⟨S,r,card,saved⟩ := ih
    apply extend_bank _ (show 2 ≤ 6*1 by decide) card saved
    convert r.sum (saved _ hp) (saved _ hq) using 1
    funext x; simp [result,value]
  | sub h hp hq ih =>
    obtain ⟨S,r,card,saved⟩ := ih
    apply extend_bank _ (show 2 ≤ 6*1 by decide) card saved
    convert r.sum (saved _ hp) (saved _ hq).neg using 1
    funext x; simp only [result,value,← MvPolynomial.coe_eval₂Hom,map_add,map_neg,sub_eq_add_neg]
  | mul h hp hq ih =>
    obtain ⟨S,r,card,saved⟩ := ih
    apply extend_bank _ (show 6 ≤ 6*1 by decide) card saved
    convert r.product (saved _ hp) (saved _ hq) using 1
    funext x; simp [result,value]

lemma bounded [Fintype K] {P : Set (MvPolynomial N ℤ)} {l : ℕ} (h : StraightLine N P l)
    (f : K → MvPolynomial N ℤ) (out : ∀ k, f k ∈ P) :
    ∃ (W : Type) (_ : Fintype W) (c : Circuit W N K), Compiler c f ∧
      Fintype.card W ≤ 2 * Fintype.card N + 2 + 6*l + Fintype.card K := by
  obtain ⟨S,r,card,saved⟩ := simulate h
  choose a ha b hb eq using fun k => saved _ (out k)
  let U := Finset.univ.image (fun k => add (a k) (b k))
  let T := S ∪ U
  have st : S ⊆ T := Finset.subset_union_left
  have mem (k) : add (a k) (b k) ∈ T :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  have cl {e} (he : e ∈ T) : terms e ⊆ (T : Set (Expr N)) := by
    rcases Finset.mem_union.mp he with he|he
    · exact (r.closed he).trans (show (S : Set (Expr N)) ⊆ T from st)
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
    rw [terms]
    exact Set.insert_subset (mem k) ((Set.union_subset (r.closed (ha k)) (r.closed (hb k))).trans
      (show (S : Set (Expr N)) ⊆ T from st))
  obtain ⟨c,C⟩ := assemble f T a b eq (st r.two_mem) (fun i t => st (r.inputs i t))
    (fun k => st (ha k)) (fun k => st (hb k)) mem cl
  refine ⟨T,inferInstance,c,C,?_⟩
  rw [Fintype.card_coe]
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add card (Finset.card_image_le.trans (le_of_eq Finset.card_univ))

end Expr
end Mnev
