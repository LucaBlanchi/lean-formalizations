module

public import Proofs.Control
import Mathlib.Tactic.Positivity

/-! A transitive family of signed permutations makes average bias
achievable on every input, using a single coherently controlled protocol. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X A : Type} {enc : X → Cube A} {F : Vec X} {n t : ℕ}

theorem symmetric.words (h : symmetric enc F) (n : ℕ) :
    symmetric (codes enc n) (masses F n) := by
  intro x y
  choose σ hσ e using fun i => h (x i) (y i)
  refine ⟨Equiv.piCongrRight σ,⟨?_,?_⟩,funext e⟩
  · choose c hc he using fun i => (hσ i).1
    refine ⟨∏ i,c i,by rw [← prod_mul_distrib];simp [hc],?_⟩
    intro w
    change (∏ i,F (σ i (w i))) = _ * (∏ i,F (w i))
    simp [he,prod_mul_distrib]
  rintro ⟨i,j⟩
  obtain ⟨k,b,hb,hh⟩ := (hσ i).2 j
  exact ⟨(i,k),b,hb,fun w => hh (w i)⟩

abbrev Orbit (enc : X → Cube A) (F : Vec X) := {σ : Equiv.Perm X // inputSymmetry enc F σ}

def compose (g h : Orbit enc F) : Orbit enc F := by
  refine ⟨h.val.trans g.val,⟨?_,?_⟩⟩
  · obtain ⟨c,hc,he⟩ := g.property.1
    obtain ⟨d,hd,hf⟩ := h.property.1
    exact ⟨c*d,by rw [mul_mul_mul_comm,hc,hd,one_mul],fun x => by
      change F (g.val (h.val x)) = _
      rw [he,hf,mul_assoc]⟩
  intro i
  obtain ⟨j,c,hc,he⟩ := g.property.2 i
  obtain ⟨k,d,hd,hf⟩ := h.property.2 j
  exact ⟨k,c*d,by rw [mul_mul_mul_comm,hc,hd,one_mul],fun x => by
    change phase (enc (g.val (h.val x))) (some i) = _
    rw [he,hf,mul_assoc]⟩

instance orbit_has : Nonempty (Orbit enc F) := by
  exact ⟨Equiv.refl _,⟨1,by simp,fun _ => by simp⟩,fun i => ⟨i,1,by simp,by simp⟩⟩

variable [Fintype X] [Nonempty X]

theorem orbit_average (h : symmetric enc F) (f : Vec X) (x : X) :
    (Fintype.card (Orbit enc F) : ℝ)⁻¹ * ∑ g : Orbit enc F, f (g.val x) =
    (Fintype.card X : ℝ)⁻¹ * ∑ y,f y := by
  have invariant (y : X) : (∑ g : Orbit enc F, f (g.val y)) =
      ∑ g : Orbit enc F, f (g.val x) := by
    obtain ⟨σ,hσ,rfl⟩ := h x y
    let a (g : Orbit enc F) := compose g ⟨σ,hσ⟩
    have hi : Function.Injective a := by
      intro g k he
      apply Subtype.ext
      ext z
      obtain ⟨z,rfl⟩ := σ.surjective z
      exact congrArg (fun t : Orbit enc F => t.val z) he
    exact (Equiv.ofBijective a ⟨hi,Finite.surjective_of_injective hi⟩).sum_comp (fun g => f (g.val x))
  have hh : (∑ y : X,∑ g : Orbit enc F, f (g.val y)) =
      ∑ _ : Orbit enc F,∑ y,f y := by
    rw [sum_comm]
    exact sum_congr rfl fun g _ => Equiv.sum_comp g.val f
  simp only [invariant,sum_const,card_univ,nsmul_eq_mul] at hh
  rw [inv_mul_eq_div,inv_mul_eq_div,div_eq_div_iff (by positivity) (by positivity)]
  simpa only [mul_comm] using hh

theorem uniform_law (X : Type) [Fintype X] [Nonempty X] : law (uniformLaw X) := by
  refine ⟨fun _ => by unfold uniformLaw; positivity,?_⟩
  simp [uniformLaw, Fintype.card_ne_zero]

omit [Nonempty X] in
theorem orbit_payoff (F : Vec X) (f : Word X n → ℝ) :
    payoff (signed (uniformLaw X) F) f = (Fintype.card (Word X n) : ℝ)⁻¹ *
      ∑ x,masses F n x * f x := by
  rw [payoff_signed]
  simp [payoff,uniformLaw,Word,masses,mul_sum]


omit [Fintype X] [Nonempty X] in
theorem combine_orbit {I : Type} [Fintype I] [Nonempty I]
    (g : I → Equiv.Perm (Word X n))
    (hg : ∀ i,inputSymmetry (codes enc n) (masses F n) (g i))
    {f : Word X n → ℝ} (hf : Interfere enc n t f) :
    ∃ k,Interfere enc n t k ∧ ∀ x,masses F n x * k x =
    (Fintype.card I : ℝ)⁻¹ * ∑ i,masses F n (g i x) * f (g i x) := by
  obtain ⟨W,_,u,v,hu,hv,he⟩ := hf
  choose c hc hsign using fun i : I => (hg i).1
  have changed (i : I) (a : Option (Fin n × A)) :
      ∃ b : Option (Fin n × A), ∃ s : ℝ, s*s=1 ∧ ∀ x,
        phase (codes enc n (g i x)) a = s * phase (codes enc n x) b := by
    cases a with
    | none => exact ⟨none,1,by simp,by simp [phase]⟩
    | some j =>
      obtain ⟨k,s,hs,e⟩ := (hg i).2 j
      exact ⟨some k,s,hs,e⟩
  choose U hU hU' using fun i : I => hu.recode (codes enc n) (fun x => codes enc n (g i x)) (changed i)
  choose V hV hV' using fun i : I => hv.recode (codes enc n) (fun x => codes enc n (g i x)) (changed i)
  let a := Real.sqrt ((Fintype.card I : ℝ)⁻¹)
  have ha : a*a = (Fintype.card I : ℝ)⁻¹ := by rw [← sq];exact Real.sq_sqrt (by positivity)
  have hb : dot (fun _ : I => a) (fun _ => a) = 1 := by simp [dot,ha,Fintype.card_ne_zero]
  have hs : dot (fun i => a*c i) (fun i => a*c i) = 1 := by
    simp [dot,mul_mul_mul_comm a _ a,hc,ha,Fintype.card_ne_zero]
  refine ⟨fun x => dot (stack (fun i => a*c i) (fun i => U i (codes enc n x)))
    (stack (fun _ => a) (fun i => V i (codes enc n x))),
    ⟨I × W,inferInstance,_,_,stack_pure _ hs U hU,stack_pure _ hb V hV,fun _ => rfl⟩,?_⟩
  intro x
  simp only [stack_dot,hU',hV',mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hsign,he]

  have scalar (a b c d : ℝ) : b*(a*c*a*d) = (a*a)*(c*b*d) := by ring
  exact (scalar a _ _ _).trans (congrArg (fun r => r*(c i*masses F n x *
    dot (u (codes enc n (g i x))) (v (codes enc n (g i x))))) ha)

theorem orbit_data (h : symmetric enc F) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (g : I → Equiv.Perm X),
      (∀ i,inputSymmetry enc F (g i)) ∧ ∀ (f : Vec X) (x : X),
        (Fintype.card I : ℝ)⁻¹ * ∑ i, f (g i x) = (Fintype.card X : ℝ)⁻¹ * ∑ y,f y :=
  ⟨Orbit enc F,inferInstance,inferInstance,fun i => i.val,fun i => i.property,orbit_average h⟩

theorem Interfere.symmetrize {f : Word X n → ℝ} (hf : Interfere enc n t f) (h : symmetric enc F) :
    ∃ g,Interfere enc n t g ∧ ∀ x,masses F n x * g x = payoff (signed (uniformLaw X) F) f := by
  obtain ⟨I,_,_,g,hg,e⟩ := orbit_data (h.words n)
  obtain ⟨k,hk,hk'⟩ := combine_orbit g hg hf
  refine ⟨k,hk,fun x => ?_⟩
  rw [orbit_payoff,hk']
  exact e (fun x => masses F n x*f x) x

theorem transitive_bias (h : symmetric enc F) (r : ℝ) :
    worstBias enc F r = priorBias enc (signed (uniformLaw X) F) r := by
  ext n a
  constructor
  · rintro ⟨f,hf,ha⟩
    exact ⟨f,hf,by rw [payoff_signed];exact le_payoff (uniform_law X) ha⟩
  rintro ⟨f,hf,ha⟩
  obtain ⟨g,hg,e⟩ := hf.symmetrize h
  exact ⟨g,hg,fun x => ha.trans (e x).ge⟩

end DirectProduct
