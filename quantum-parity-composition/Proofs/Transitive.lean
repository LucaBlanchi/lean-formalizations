module

public import Proofs.DegreeBound
import Mathlib.Tactic.Linarith

/-! If all one-bit twists have degree below the threshold, the dual
functional is saturated on every translate of the sign. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B : Type} [Fintype A] {q : ℕ}

omit [Fintype A] in
theorem substitute (τ : Cube A → Cube B) (hτ : ∀ i, (∃ c, ∀ x, sign (τ x i) = c) ∨
    ∃ j c, ∀ x, sign (τ x i) = c*sign (x j)) {u : Vec (Cube B)} (hu : u ∈ low B q) :
    (fun x => u (τ x)) ∈ low A q := by
  induction hu using Submodule.span_induction with
  | zero => exact (low A q).zero_mem
  | add _ _ _ _ h k => exact Submodule.add_mem _ h k
  | smul a _ _ h => exact (low A q).smul_mem a h
  | mem u hu =>
    obtain ⟨n,hn,a,rfl⟩ := hu
    apply low_mono (Nat.succ_le_of_lt hn)
    clear hn
    induction n with
    | zero => simpa [character] using (low_constant (B:=A) 1)
    | succ n ih =>
      have hh := ih (fun i => a i.succ)
      simp only [character,Fin.prod_univ_succ] at hh ⊢
      rcases hτ (a 0) with ⟨c,h⟩ | ⟨j,c,h⟩
      · simp only [h]
        exact low_mono (Nat.le_succ _) ((low A _).smul_mem c hh)
      simp only [h,mul_assoc]
      exact (low A _).smul_mem c (low_more hh j)

def translate (s x : Cube A) : Cube A := fun i => Bool.xor (s i) (x i)

omit [Fintype A] in
theorem shift_twist {g : Cube A → Bool} (i : A)
    (hi : (fun x => sign (x i)*sign (g x)) ∈ low A q)
    (s : Cube A) : (fun x => sign (g (translate s x)) + sign (g (translate (flip i s) x))) ∈ low A q := by
  have hh (b : Bool) : (fun x => sign b * sign (g (Function.update (translate s x) i b))) ∈ low A q := by
    let τ (x : Cube A) := Function.update (translate s x) i b
    have hu : ∀ j, (∃ c, ∀ x, sign (τ x j) = c) ∨ ∃ k c, ∀ x, sign (τ x j) = c*sign (x k) := by
      intro j
      by_cases hj : j=i
      · exact Or.inl ⟨sign b,by simp [τ,hj]⟩
      exact Or.inr ⟨j,sign (s j),fun x => by simp [τ,hj,translate,sign_xor]⟩
    simpa [τ] using substitute τ hu hi
  convert (low A q).sub_mem (hh false) (hh true) using 1
  ext x
  have e : translate (flip i s) x = Function.update (translate s x) i (!(translate s x i)) := by
    ext j
    by_cases hj : j=i
    · subst j;cases hs : s i <;> cases hx : x i <;> simp [translate,flip,hs,hx]
    simp [translate,flip,hj]
  have k : Function.update (translate s x) i (translate s x i) = translate s x := by simp
  rw [e,Pi.sub_apply]
  cases h : translate s x i <;> rw [h] at k <;> simp [k,add_comm]

theorem saturated {g : Cube A → Bool} {ψ : Vec (Cube A)} (hp : dual ψ q)
    (hs : ∀ y, ψ y * sign (g y) = |ψ y|)
    (h : ∀ i, (fun x => sign (x i)*sign (g x)) ∈ low A q) (s : Cube A) :
    ∑ y,ψ y * sign (g (translate s y)) = sign (parity A s) := by
  suffices hh : ∀ t : Finset A, ∀ v : Cube A, (∀ i, v i → i ∈ t) →
      ∑ y,ψ y * sign (g (translate v y)) = sign (parity A v) from hh univ s (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro v hv
    have e : v = fun _ => false := by ext i;simpa using hv i
    rw [e]
    have ez (x : Cube A) : translate (fun _ => false) x = x := by ext;simp [translate]
    simp only [ez,hs,hp.1,parity_sign,sign_false,prod_const_one]
  | insert j t hj ih =>
    intro v hv
    cases e : v j
    · exact ih v (fun i hi => (mem_insert.mp (hv i hi)).resolve_left (by rintro rfl;simp [e] at hi))
    have hv' : ∀ i, flip j v i → i ∈ t := by
      intro i
      by_cases h : i=j
      · simp [h,flip,e]
      simp only [flip,Equiv.coe_fn_mk,ite_eq_right h]
      exact fun hi => (mem_insert.mp (hv i hi)).resolve_left h
    have eq := hp.2 _ (shift_twist j (h j) v)
    simp only [inner,mul_add,sum_add_distrib,ih _ hv',parity_flip] at eq
    linarith

theorem from_twists {g : Cube A → Bool} (h : ∀ i, (fun x => sign (x i)*sign (g x)) ∈ low A (td g)) :
    ∃ b, ∀ x, g x = Bool.xor (parity A x) b := by
  obtain ⟨ψ,hp,hs⟩ := dual_exists g
  have hn : ∃ y, ψ y ≠ 0 := by
    by_contra! hzero
    have := hp.1
    simp [hzero] at this
  obtain ⟨y,hy⟩ := hn
  have he (s : Cube A) : g (translate s y) = Bool.xor (parity A s) (g y) := by
    by_contra hne
    let a (z : Cube A) := sign (parity A s) * (ψ z * sign (g (translate s z)))
    have eq : ∑ z,a z < ∑ z,|ψ z| := by
      apply sum_lt_sum
      · intro z _
        calc
          _ ≤ |a z| := le_abs_self _
          _ = _ := by simp [a,abs_mul]
      refine ⟨y,mem_univ _,?_⟩
      have hh : a y = -|ψ y| := by
        rw [← hs]
        unfold a
        cases e : parity A s <;> cases f : g y <;> cases k : g (translate s y) <;>
          simp [e,f,k] at hne ⊢
      rw [hh]
      linarith [abs_pos.mpr hy]
    unfold a at eq
    rw [← mul_sum,saturated hp hs h,sign_mul,hp.1] at eq
    exact lt_irrefl _ eq
  refine ⟨Bool.xor (parity A y) (g y),fun x => ?_⟩
  have e : translate (translate x y) y = x := by ext;simp [translate]
  have k : parity A (translate x y) = Bool.xor (parity A x) (parity A y) := by
    have hu : sign (parity A (translate x y)) = sign (Bool.xor (parity A x) (parity A y)) := by
      simp only [sign_xor,parity_sign,translate,prod_mul_distrib]
    cases e₁ : parity A (translate x y) <;> cases e₂ : Bool.xor (parity A x) (parity A y) <;>
      simp [e₁,e₂] at hu ⊢ <;>norm_num at hu
  specialize he (translate x y)
  rw [e,k,Bool.xor_assoc] at he
  exact he

theorem transitive (g : Cube A → Bool) (hne : ∃ x y, g x ≠ g y)
    (ht : ∀ i j, ∃ e : A ≃ A, e i = j ∧ ∀ x : Cube A, g (x ∘ e) = g x)
    (hd : td g = L₀ g) :
    ∃ b, ∀ x, g x = Bool.xor (parity A x) b := by
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (cost_pos hne).ne'
  obtain ⟨i,hi⟩ := last_coordinate hq
  apply from_twists
  intro j
  obtain ⟨e,he,hu⟩ := ht i j
  rw [hd,hq]
  have h := substitute (fun x : Cube A => x ∘ e) (fun k => Or.inr ⟨e k,1,fun x => by simp⟩) hi
  simpa only [hu,Function.comp_apply,he] using h

end ParityComposition
