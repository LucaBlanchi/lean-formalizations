module
public import Proofs.Switch
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}
namespace Rotor
variable {G H I : Type} [Group G] [Group H] [AddCommGroup I] {S : I → G} {n : ℕ}

def reduce (q : G →* H) (x : State n I G) : State n I H := fun i =>
  (q (x i).1,(x i).2)

theorem reduce_action (q : G →* H) (c : Choices I) (x : State n I G) :
    reduce q (action S c x) = action (q ∘ S) c (reduce q x) := by
  rcases c with ⟨_|_,a,b⟩ <;> funext i <;>
    simp only [reduce,action,push,change,next,prev,Bool.false_eq_true,ite_true,ite_false]
  all_goals split_ifs <;> simp [turn]

theorem perm_quotient {X Y L : Type} [Group L] (q : X → Y) (F : L →* Equiv.Perm X)
    (h : ∀ g, ∀ x y, q x = q y → q (F g x) = q (F g y)) :
    ∃ f : L →* Equiv.Perm (range q), ∀ g x, (f g ⟨q x,mem_range_self x⟩).val = q (F g x) := by
  choose r hr using fun y : range q => y.property
  let A (g : L) (y : range q) : range q := ⟨q (F g (r y)),mem_range_self _⟩
  have act (g : L) (x : X) : (A g ⟨q x,mem_range_self x⟩).val = q (F g x) :=
    h g _ _ (hr _)
  have one (y) : A 1 y = y := by
    apply Subtype.ext
    simp [A,hr]
  have mul (g k : L) (y : range q) : A (g*k) y = A g (A k y) := by
    apply Subtype.ext
    have e := act g (F k (r y))
    simpa only [A,map_mul,Equiv.Perm.mul_apply] using e.symm
  let p (g : L) : Equiv.Perm (range q) :=
    ⟨A g,A g⁻¹,fun y => by rw [← mul,inv_mul_cancel,one],
      fun y => by rw [← mul,mul_inv_cancel,one]⟩
  exact ⟨⟨⟨p,Equiv.ext one⟩,fun g k => Equiv.ext (mul g k)⟩,act⟩

theorem shift_rf [Finite I] [Group.ResiduallyFinite G] (hn : 1 < n) (h : Mark S) :
    Group.ResiduallyFinite (Shift n h) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro g hg
  have ne : ∃ x i, g.val x i ≠ x i := by
    by_contra! h
    exact hg (Subtype.ext (Equiv.ext fun x => funext (h x)))
  obtain ⟨x,i,hi⟩ := ne
  obtain ⟨K,_,_,q,hq⟩ : ∃ (K : Type) (_ : Group K) (_ : Finite K) (q : G →* K),
      reduce q (g.val x) ≠ reduce q x := by
    by_cases e : (g.val x i).1 = (x i).1
    · exact ⟨Unit,inferInstance,inferInstance,1,fun he => hi (Prod.ext e (congrArg (fun z : Unit × I => z.2) (congrFun he i)))⟩
    obtain ⟨N,hN⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite _ _ e
    exact ⟨G ⧸ N.toSubgroup,inferInstance,inferInstance,QuotientGroup.mk' N.toSubgroup,
      fun he => hN (congrArg (fun z : (G ⧸ N.toSubgroup) × I => z.1) (congrFun he i))⟩
  have stable (p : Shift n h) (a b : State n I G) (hab : reduce q a = reduce q b) :
      reduce q (p.val a) = reduce q (p.val b) := by
    obtain ⟨w,rfl⟩ := (shift_sym hn h).word p
    induction w with
    | nil => exact hab
    | cons c w ih =>
      rw [List.map_cons,List.prod_cons,Subgroup.coe_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
      change reduce q (action S (reverse c) _) = reduce q (action S (reverse c) _)
      rw [reduce_action,reduce_action,ih]
  obtain ⟨f,hf⟩ := perm_quotient (reduce (n := n) (I := I) q) (Shift n h).subtype stable
  refine ⟨_,inferInstance,inferInstance,f,fun he => hq ?_⟩
  have hx := hf g x
  rw [he] at hx
  exact hx.symm

/-- Transporting a reference register by a change of initial data
commutes with twisting, by transitivity of the labels. -/
def translate (F : I → G →* G) (a z : G × I) : G × I :=
  (a.1 * F a.2 z.1,z.2+a.2)

theorem translate_action {F : I → G →* G} (hf : ∀ a i, F a (S i) = S (i+a))
    (c : Choices I) :
    ∃ p : Pos n → Pos n, ∀ (x y : State n I G) i,
      action S c (fun j => translate F (x j) (y j)) i =
        translate F (x (p i)) (action S c y i) := by
  have turn' (a z : G × I) : turn S (translate F a z) = translate F a (turn S z) := by
    simp [translate,turn,hf,mul_assoc]
  have ch (a : I) (x y : State n I G) :
      change a (fun j => translate F (x j) (y j)) = fun j => translate F (x j) (change a y j) := by
    funext j
    simp [change,translate,add_right_comm]
  rcases c with ⟨t,a,b⟩
  let p := if t then finRotate (n+1) else (finRotate (n+1)).symm
  refine ⟨p,?_⟩
  intro x y
  have tr : push S t (fun j => translate F (x j) (change a y j)) =
      fun j => translate F (x (p j)) (push S t (change a y) j) := by
    funext j
    cases t
    · by_cases h : j = 0
      · simp only [push,p,prev,h,Bool.false_eq_true,ite_false,ite_true,prev_zero,turn']
      simp only [push,p,prev,Bool.false_eq_true,ite_false,ite_eq_right h]
    · by_cases h : j = Fin.last n
      · simp only [push,p,next,h,ite_true,finRotate_last,turn']
      simp only [push,p,next,ite_true,ite_eq_right h]
  intro i
  simp only [action,ch,tr]

def state (h : Mark S) (g : Shift n h) : State n I G := g.val⁻¹ zeroState

theorem finite_states [Finite I] (hn : 1 < n) (h : Mark S) (hs : TransitiveMark S)
    {A : Set (State n I G)} (ha : A.Finite) :
    (state h ⁻¹' A).Finite := by
  choose F hf using hs
  have aux (g : Shift n h) : ∃ p : Pos n → Pos n,
      ∀ x : State n I G, ∀ i, g.val⁻¹ x i = translate F (x (p i)) (state h g i) := by
    have trans (k : Shift n h) : ∃ p : Pos n → Pos n, ∀ x y : State n I G, ∀ i,
        k.val (fun j => translate F (x j) (y j)) i =
          translate F (x (p i)) (k.val y i) := by
      obtain ⟨w,rfl⟩ := (shift_sym hn h).word k
      induction w with
      | nil => exact ⟨id,by intros;rfl⟩
      | cons c w ih =>
        obtain ⟨p,hp⟩ := ih
        obtain ⟨q,hq⟩ := translate_action (n := n) hf (reverse c)
        refine ⟨p ∘ q,?_⟩
        intro x y i
        rw [List.map_cons,List.prod_cons,Subgroup.coe_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
        rw [funext (hp x y)]
        exact hq (x ∘ p) _ _
    obtain ⟨p,hp⟩ := trans g⁻¹
    refine ⟨p,?_⟩
    intro x i
    have e : (fun j => translate F (x j) ((zeroState : State n I G) j)) = x := by
      funext j; simp [zeroState,translate]
    have hh := hp x zeroState i
    rw [e] at hh
    exact hh
  choose p hp using aux
  let f (g : Shift n h) := (p g,state h g)
  have inj : Injective f := by
    intro u v e
    apply Subtype.ext
    apply inv_injective
    apply Equiv.ext
    intro x
    funext i
    have he : p u = p v := congrArg Prod.fst e
    have he' : state h u = state h v := congrArg Prod.snd e
    rw [hp,hp,he,he']
  exact ((Set.finite_univ.prod ha).preimage inj.injOn).subset
    (fun g hg => ⟨mem_univ _,hg⟩)

end Rotor
end
end SpectralRadii.Walk
