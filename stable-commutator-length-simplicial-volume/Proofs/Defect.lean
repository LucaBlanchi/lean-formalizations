module
public import Proofs.Double
public import Proofs.Realize
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Rot
open Function Classical Set

open scoped commutatorElement

open Two

def tau (g : U) : ℝ := g.val.translationNumber

theorem tau_hom : Homog tau :=
  ⟨CircleDeg1Lift.translationNumber_zpow,fun a b => CircleDeg1Lift.translationNumber_conj_eq a b.val⟩

theorem tau_near (g : U) : |act g 0 - tau g| ≤ 1 := by
  rw [← Real.dist_eq];exact g.val.dist_map_zero_translationNumber_le

theorem tau_le (f g : U) : tau ⁅f,g⁆ ≤ 1 := by
  by_contra! h
  have cmp : (tr 1 * (g*f)).val ≤ (f*g).val := by
    intro x
    have hh := CircleDeg1Lift.lt_map_of_nat_lt_translationNumber (⁅f,g⁆:U).val
      (show ((1:ℕ):ℝ) < tau ⁅f,g⁆ by simpa) (act (g*f) x)
    change act (g*f) x + ((1:ℕ):ℝ) < act ⁅f,g⁆ (act (g*f) x) at hh
    rw [← mul_act,show ⁅f,g⁆ * (g*f)=f*g by rw [commutatorElement_def];group,Nat.cast_one,add_comm] at hh
    exact hh.le
  have e : Commute (tr 1).val (g*f).val := by
    have hc := central_tr (-1) (g*f)
    simp only [Int.cast_neg,Int.cast_one,neg_neg] at hc
    exact congrArg Units.val hc.eq
  have H := CircleDeg1Lift.translationNumber_mono cmp
  rw [Units.val_mul _ (g*f),CircleDeg1Lift.translationNumber_mul_of_commute e,
    show (tr 1).val.translationNumber=1 from CircleDeg1Lift.translationNumber_translate _] at H
  have he := tau_hom.conj f (g*f)
  rw [show f*(g*f)*f⁻¹=f*g by group] at he
  change 1 + tau (g*f) ≤ tau (f*g) at H
  linarith

theorem tau_bound : Bound tau 1 := by
  apply sharp tau_hom
  · intro x y
    have h1 := distortion x (act y 0) 0
    have h2 := distortion x 0 (act y 0)
    have h3 := abs_le.mp (tau_near (x*y))
    rw [mul_act] at h3
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (tau_near x),abs_le.mp (tau_near y)]
  · intro x y
    have h := tau_le y x
    rw [show ⁅y,x⁆ = ⁅x,y⁆⁻¹ by simp only [commutatorElement_def];group,tau_hom.inv] at h
    exact abs_le.mpr ⟨by linarith,tau_le _ _⟩

variable {X : Type}
def evalQ (x : X) : Dual (X → U) := Finsupp.linearCombination ℝ (fun f => tau (f x))

theorem eval_QM (x : X) : QM 1 (evalQ x) := by
  apply dual_of_homog
  · constructor
    · intro f n;rw [Pi.pow_apply,tau_hom.power]
    · intro f g;exact tau_hom.conj (f x) (g x)
  exact fun f g => tau_bound _ _

theorem lower_dual {G : Type} [Group G] {q : Dual G} (h : QM 1 q) {n : ℕ} {a : G}
    (hc : Cost n a) : |q (atom a)| ≤ 2*n := by
  induction n generalizing a with
  | zero => simp [show a=1 from hc,h.one]
  | succ n ih =>
    obtain ⟨x,y,b,rfl,hb⟩ := hc
    have he := comm_bound h ⁅x,y⁆ ⟨x,y,rfl⟩
    rw [Nat.cast_succ,abs_le];constructor <;> linarith [abs_le.mp he,
      abs_le.mp (ih hb),abs_le.mp (h.defect ⁅x,y⁆ b)]

theorem refinement {k : ℕ} {f : X → U} (h : ∀ x, Cost k (f x)) :
    ∃ B : Set (X → U), B.Finite ∧ (∀ g ∈ B, Tame g) ∧
      ∀ S : Subgroup (W (X → U)), (∀ a ∈ B, ∀ b ∈ B, diag ⁅a,b⁆ ∈ S) → diag f ∈ S := by
  induction k generalizing f with
  | zero =>
    have e : f=1 := funext fun x => h x
    exact ⟨∅,finite_empty,by simp,fun _ _ => by simp [e]⟩
  | succ k ih =>
    simp only [Cost] at h
    choose p q g e hg using h
    obtain ⟨B,hB,ht,he⟩ := ih hg
    let a (x : X) := normal (p x)
    let b (x : X) := normal (q x)
    refine ⟨insert a (insert b B),(hB.insert _).insert _,?_,?_⟩
    · intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl|hu
      · exact fun _ => normal_bound _
      rcases Set.mem_insert_iff.mp hu with rfl|hu
      · exact fun _ => normal_bound _
      exact ht u hu
    intro S hs
    have hh := he S (fun x hx y hy => hs x (by simp [hx]) y (by simp [hy]))
    have h' : ⁅a,b⁆ * g = f := by
      funext i
      change ⁅normal (p i),normal (q i)⁆ * g i=f i
      rw [normal_comm,e]
    rw [← h',map_mul]
    exact S.mul_mem (hs _ (by simp) _ (by simp)) hh

theorem lift_many (A : Set (X → U)) (ha : A.Countable) (ht : ∀ g ∈ A, Tame g) :
    ∃ S : Subgroup (W (X → U)), Binary S ∧ (∀ g ∈ A, diag g ∈ S) ∧
      ∀ x : X, ∃ p : Dual S, QM 1 p ∧ ∀ g : S, ∀ f : X → U,
        (g : W (X → U)) = diag f → p (atom g) = tau (f x) := by
  let : Countable A := ha
  have hc (g : A) (x : X) : Cost (1+4) (g.val x) :=
    cost_upper (by push_cast;linarith [ht g.val g.property x])
  choose B hB hb he using fun g => refinement (hc g)
  let C := insert (1 : X → U) (⋃ g, B g)
  have incl (g : A) : B g ⊆ C := (subset_iUnion B g).trans (subset_insert _ _)
  have tame (f : X → U) (hf : f ∈ C) : Tame f := by
    rcases Set.mem_insert_iff.mp hf with rfl|hf
    · intro x;simp
    obtain ⟨g,hg⟩ := mem_iUnion.mp hf
    exact hb g _ hg
  obtain ⟨S,hs,hc',hQ⟩ := capture C ((countable_iUnion fun g => (hB g).countable).insert _)
    ⟨_,Set.mem_insert _ _⟩
  refine ⟨S,hs,fun g hg => he ⟨g,hg⟩ S (fun a ha b hb' =>
    hc' _ (incl _ ha) _ (incl _ hb')),?_⟩
  intro x
  have h : ∀ f ∈ C, |evalQ x (atom f)| ≤ 2 := by
    intro f hf
    simp only [evalQ,atom,Finsupp.linearCombination_single,one_smul]
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (tau_near (f x)),abs_le.mp (tame f hf x)]
  obtain ⟨p,hp,ee⟩ := lifted (eval_QM x) zero_le_one
    (hQ _ zero_le_one _ (eval_QM x) ⟨2,by norm_num,h⟩)
  refine ⟨p,hp,fun g f e => ?_⟩
  rw [ee _ _ e];simp [evalQ,atom]

end DiagonalAmalgam.Rot
end
