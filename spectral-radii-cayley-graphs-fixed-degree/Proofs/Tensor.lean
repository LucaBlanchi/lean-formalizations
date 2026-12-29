module
public import Proofs.IntervalReal

@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
/- Symmetric markings allow the two orientations of an odd cycle. -/
section
variable {G I : Type} [Group G] {S : I → G}
structure Sym (S : I → G) : Prop where
  inj : Injective S
  nontriv : ∀ i, S i ≠ 1
  rev : ∀ i, ∃ j, S i * S j = 1
  gen : Subgroup.closure (range S) = ⊤

theorem Mark.sym (h : Mark S) : Sym S :=
  ⟨h.inj,h.nontriv,fun i => ⟨i,h.square i⟩,h.gen⟩

theorem Sym.word (h : Sym S) (g : G) : ∃ w : List I, (w.map S).prod = g := by
  suffices ∀ x ∈ Subgroup.closure (range S), ∃ w : List I, (w.map S).prod = x from
    this g (by rw [h.gen]; trivial)
  intro x hx
  induction hx using Subgroup.closure_induction with
  | one => exact ⟨[],rfl⟩
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨[i],by simp⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a++b,by simp⟩
  | inv _ he hx =>
    clear he
    obtain ⟨a,rfl⟩ := hx
    induction a with
    | nil => exact ⟨[],by simp⟩
    | cons i l ih =>
      obtain ⟨w,hw⟩ := ih
      obtain ⟨j,hj⟩ := h.rev i
      exact ⟨w++[j],by simp [hw,inv_eq_of_mul_eq_one_right hj]⟩

end

variable {G I : Type} [Group G] [Fintype I] {S : I → G}

variable {H J : Type} [Group H] [Fintype J] {T : J → H}

def cart (S : I → G) (T : J → H) : I ⊕ J → G × H
  | .inl i => (S i,1)
  | .inr j => (1,T j)

omit [Fintype I] [Fintype J] in
theorem cart_sym (hs : Sym S) (ht : Sym T) : Sym (cart S T) := by
  constructor
  · intro x y he
    cases x <;> cases y <;> simp [cart,hs.inj.eq_iff,ht.inj.eq_iff,hs.nontriv,ht.nontriv] at *
    all_goals aesop
  · rintro (i|j) <;> simp [cart,Prod.mk_eq_one,hs.nontriv,ht.nontriv]
  · rintro (i|j)
    · obtain ⟨k,hk⟩ := hs.rev i
      exact ⟨.inl k,by simp [cart,Prod.mk_mul_mk,hk]⟩
    · obtain ⟨k,hk⟩ := ht.rev j
      exact ⟨.inr k,by simp [cart,Prod.mk_mul_mk,hk]⟩
  apply top_unique
  rintro ⟨g,k⟩ _
  let M := Subgroup.closure (range (cart S T))
  have a : Subgroup.closure (range S) ≤ M.comap (MonoidHom.inl G H) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact Subgroup.subset_closure (k := range (cart S T)) ⟨Sum.inl i,rfl⟩
  have b : Subgroup.closure (range T) ≤ M.comap (MonoidHom.inr G H) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨j,rfl⟩
    exact Subgroup.subset_closure (k := range (cart S T)) ⟨Sum.inr j,rfl⟩
  have hh : (g,(1:H)) ∈ M := a (show g ∈ Subgroup.closure (range S) by rw [hs.gen];trivial)
  have hk : ((1:G),k) ∈ M := b (show k ∈ Subgroup.closure (range T) by rw [ht.gen];trivial)
  simpa [Prod.mk_mul_mk] using M.mul_mem hh hk

omit [Fintype I] [Fintype J] in
theorem cart_mark (hs : Mark S) (ht : Mark T) : Mark (cart S T) := by
  have h := cart_sym hs.sym ht.sym
  refine ⟨h.inj,h.nontriv,?_,h.gen⟩
  rintro (i|j) <;> simp [cart,Prod.mk_mul_mk,hs.square,ht.square]

def left (S : I → G) (f : G × H → ℝ) (x : G × H) := ∑ i, f (x.1 * S i,x.2)
def right (T : J → H) (f : G × H → ℝ) (x : G × H) := ∑ j, f (x.1,x.2 * T j)

theorem adj_cart (f : G × H → ℝ) (x : G × H) :
    adj (cart S T) f x = left S f x + right T f x := by
  rcases x with ⟨g,k⟩
  simp [adj,cart,Fintype.sum_sum_type,Prod.mk_mul_mk,left,right]

theorem cart_super {a b : ℝ} (ha : Super S a) (hb : Super T b) :
    Super (cart S T) (a+b) := by
  obtain ⟨f,pf,hf⟩ := ha
  obtain ⟨g,pg,hg⟩ := hb
  refine ⟨fun x => f x.1 * g x.2, fun _ => mul_pos (pf _) (pg _),?_⟩
  rintro ⟨x,y⟩
  simp only [adj_cart,left,right,← Finset.sum_mul,← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_right (hf x) (pg y).le
  have h2 := mul_le_mul_of_nonneg_left (hg y) (pf x).le
  unfold adj at h1 h2
  linarith

theorem left_comm : Function.Commute (adj (cart S T)) (left S) := by
  intro u
  funext x
  simp only [adj_cart,left,right,Finset.sum_add_distrib]
  exact congrArg (_ + ·) Finset.sum_comm

omit [Group H] in
theorem iter_ge (S : I → G) (f : G × H → ℝ) (pf : ∀ x, 0 < f x) (n : ℕ)
    (x : G × H) (g : G) : steps S n g * f x ≤ (left S)^[n] f (x.1*g,x.2) := by
  induction n generalizing g with
  | zero =>
    simp only [steps_zero,mass,iterate_zero_apply]
    split
    · subst g; simp
    · rw [zero_mul]; exact (pf _).le
  | succ n ih =>
    rw [steps_succ,adj,Finset.sum_mul,iterate_succ_apply',left]
    simp only [mul_assoc]
    exact Finset.sum_le_sum fun i _ => ih _

/-- Polynomial averaging over a single coordinate increases its lower bound,
while preserving the global supersolution inequality. -/
theorem amplify {l u : ℝ} (hs : Super (cart S T) l) (hu : 0 < u) (n : ℕ)
    (hn : u^(n+1) ≤ steps S (n+1) 1) : Super T (l-u) := by
  obtain ⟨f,pf,hf⟩ := hs
  have aux (k : ℕ) : ∃ v : G × H → ℝ, (∀ x, 0 < v x) ∧
      (∀ x, adj (cart S T) v x ≤ l * v x) ∧
      ∀ x, left S v x - u*v x = (left S)^[k+1] f x - u^(k+1) * f x := by
    induction k with
    | zero => exact ⟨f,pf,hf,by simp⟩
    | succ k ih =>
      obtain ⟨v,pv,hv,eq⟩ := ih
      let g := fun x => left S v x + u^(k+1) * f x
      refine ⟨g,fun x => add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => (pv _).le)
        (mul_pos (pow_pos hu _) (pf x)),?_,?_⟩
      · intro x
        have h1 : adj (cart S T) (left S v) x ≤ l * left S v x := by
          rw [left_comm v,left,left,Finset.mul_sum]
          exact Finset.sum_le_sum fun _ _ => hv _
        have hh := mul_le_mul_of_nonneg_left (hf x) (pow_nonneg hu.le (k+1))
        simp only [g,adj,Finset.sum_add_distrib,← Finset.mul_sum] at *
        linarith
      · intro x
        have e : left S (left S v) x - u * left S v x =
            (left S)^[k+2] f x - u^(k+1) * left S f x := by
          rw [iterate_succ_apply' (left S) (k+1),left,left,left,left,Finset.mul_sum,Finset.mul_sum,
            ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => eq _
        change (∑ i, (left S v (x.1 * S i,x.2) + u^(k+1) * f (x.1 * S i,x.2))) -
          u * (left S v x + u^(k+1)*f x) = _
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        change left S (left S v) x + u^(k+1)*left S f x - _ = _
        rw [pow_succ u (k+1)]
        linarith
  obtain ⟨v,pv,hv,eq⟩ := aux n
  refine ⟨fun y => v (1,y),fun _ => pv _,?_⟩
  intro y
  let x : G × H := (1,y)
  have hh := (mul_le_mul_of_nonneg_right hn (pf x).le).trans (iter_ge S f pf (n+1) x 1)
  rw [mul_one,Prod.mk.eta] at hh
  have hy := hv x
  rw [adj_cart] at hy
  change right T v x ≤ (l-u) * v x
  linarith [eq x]

theorem add_sym_top {a b : ℝ} (hs : Sym S) (ht : Sym T) (ha : Top S a) (hb : Top T b) :
    Top (cart S T) (a+b) := by
  obtain ⟨r,hr⟩ := top_exists (cart S T)
  have up : r ≤ a+b := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro c hc
    let d := (c-a-b)/2
    have e : c = a+d+(b+d) := by unfold d;ring
    rw [e]
    exact hr.2 (super_bound _ (cart_super
      (super_of_bound_of_words hs.word ha.1 (by unfold d; linarith))
      (super_of_bound_of_words ht.word hb.1 (by unfold d; linarith))))
  have lo : a+b ≤ r := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro l hl
    have h := super_of_bound_of_words (cart_sym hs ht).word hr.1 hl
    have bl : b ≤ l := by
      obtain ⟨f,pf,hf⟩ := h
      apply hb.2
      apply super_bound
      refine ⟨fun y => f (1,y),fun _ => pf _,fun y => ?_⟩
      have hh := hf (1,y)
      rw [adj_cart] at hh
      exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => (pf _).le))) hh
    by_contra! hlt
    obtain ⟨u,hu,hu'⟩ := exists_between (by linarith : l-b < a)
    have pu : 0 < u := by linarith
    have he : ¬ ∀ n : ℕ, steps S n 1 ≤ u^n := fun h => hu'.not_ge (ha.2 ⟨pu.le,h⟩)
    push Not at he
    obtain ⟨n,hn⟩ := he
    cases n with
    | zero => simp [mass] at hn
    | succ n => linarith [show b ≤ l-u from hb.2 (super_bound _ (amplify h pu n hn.le))]
  rwa [le_antisymm lo up]

theorem add_top {a b : ℝ} (hs : Mark S) (ht : Mark T) (ha : Top S a) (hb : Top T b) :
    Top (cart S T) (a+b) := add_sym_top hs.sym ht.sym ha hb

theorem add_Y (i j : ℕ) (x y : ℝ) (hx : x ∈ Y i) (hy : y ∈ Y j) : x+y ∈ Y (i+j) := by
  obtain ⟨G,I,_,_,S,hi,hs,ha,hG⟩ := hx
  obtain ⟨H,J,_,_,T,hj,ht,hb,hH⟩ := hy
  exact ⟨_,_,_,_,cart S T,by simp [hi,hj],cart_mark hs ht,add_top hs ht ha hb,inferInstance⟩

end
end SpectralRadii.Walk
