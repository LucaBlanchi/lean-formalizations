module
public import Proofs.Cheeger
public import Mathlib.Tactic.Group
@[expose] public section
noncomputable section
namespace Cheeger.Four
open Finset Classical
open scoped commutatorElement
variable {G : Type} [Group G]


def D : Code where
  allow i := i = 2 ∨ i = -2 ∨ i = 3 ∨ i = -3
  sym := by intros; omega
  ir := by omega

theorem sparse (n : ℕ) (C : Finset ℕ) (sub : C ⊆ range n)
    (h : D.Clique C) : (C.card : ℝ) ≤ n * (1/3 : ℝ) + 1 := by
  by_cases hn : C.Nonempty
  · obtain ⟨i,hi,lo⟩ := C.exists_min_image id hn
    obtain ⟨j,hj,up⟩ := C.exists_max_image id hn
    by_cases e : i = j
    · have l : C.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        simpa [e] using (le_antisymm ((up x hx).trans (by simpa [e] using lo y hy))
          ((up y hy).trans (by simpa [e] using lo x hx)) : id x = id y)
      have : (C.card:ℝ) ≤ 1 := by exact_mod_cast l
      linarith [(Nat.cast_nonneg (α:=ℝ) n)]
    have b := h _ hi _ hj e
    simp [D] at b
    have r := lo j hj
    have t := mem_range.mp (sub hj)
    simp only [id_eq] at r
    have a : C ⊆ {i,j} := by
      intro k hk
      by_contra v
      simp at v
      have l := lo k hk
      have u := up k hk
      have m := h _ hk _ hj v.2
      have g := h _ hk _ hi v.1
      simp [D] at l u m g
      omega
    have c : (C.card:ℝ) ≤ 2 := by exact_mod_cast (card_le_card a).trans (by simp [e])
    have : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  simp [not_nonempty_iff_eq_empty.mp hn];positivity

variable {t a : G}
theorem sharp (f : G →* D.group) (u : f t = D.time) (v : f a = D.light)
    (c : Commute a ((t^2)⁻¹*a*t^2)) : EdgeCheeger t a (1/3) := by
  rw [edge_iff,show (1:ℝ)/3 = (1-1/3)/2 by norm_num]
  constructor
  · rintro _ ⟨F,hF,rfl⟩
    apply lower_estimate t a _ (D.flag false ∘ f) (D.flag true ∘ f)
      (fun _ => D.flag_pos _ _) (fun _ => D.flag_pos _ _) ?_ ?_ F hF
    · intro g;simpa only [Function.comp_apply,map_mul,v] using
        (show 1 ≤ D.flag false (f g) + D.flag true (f (a*g)) from by rw [map_mul,v];exact D.cover _)
    intro g n
    simp only [prefixSum,Function.comp_apply,map_mul,map_pow,u,Code.flags,← sum_filter,
      sum_const,nsmul_eq_mul,mul_one]
    apply sparse n _ (filter_subset _ _)
    intro i hi j hj ne
    obtain ⟨b,hb⟩ := (mem_filter.mp hi).2
    obtain ⟨d,hd⟩ := (mem_filter.mp hj).2
    have e := Stacks.both D.swap (D.enabled (f g)) hb hd (by simp [ne])
    simpa [Code.edge] using e
  intro r hr
  let b := (t^2)⁻¹*a*t^2
  let p (z : ℕ × ℕ × ℕ) := t^z.1*(a^z.2.1*b^z.2.2)
  have e (z : ℕ × ℕ × ℕ) :
      f (p z) = D.time^z.1*(D.unitMove 0 ^ z.2.1 * (D.unitMove 2) ^ z.2.2) := by
    simp [p,b,Code.unitMove,u,v]
  have pinj : Function.Injective p := by
    intro x y he
    have q := congrArg f he
    rw [e,e] at q
    have coord (m n : ℕ) : (D.atZero (D.unitMove 0^m * D.unitMove 2^n)).z = 0 ∧
        (D.atZero (D.unitMove 0^m * D.unitMove 2^n)).count 0 = m ∧
        (D.atZero (D.unitMove 0^m * D.unitMove 2^n)).count 2 = n := by
      let s := (D.unitMove 2^n).val Code.initial
      have d := D.power_formula 2 n Code.initial
      have g := D.power_formula 0 m s
      change ((D.unitMove 0^m).val s).z = 0 ∧ ((D.unitMove 0^m).val s).count 0 = m ∧
        ((D.unitMove 0^m).val s).count 2 = n
      simp only [g.1,g.2,s,d.1,d.2];norm_num [Code.initial]
    have w := congrArg D.atZero q
    change (D.time^x.1).val (D.atZero _) = (D.time^y.1).val (D.atZero _) at w
    rw [D.time_pow,D.time_pow] at w
    have j := congrArg Code.State.z w
    have k := congrArg (fun s => s.count 0) w
    have m := congrArg (fun s => s.count 2) w
    simp only [(coord _ _).1,(coord _ _).2.1,(coord _ _).2.2,zero_add,Nat.cast_inj] at j k m
    exact Prod.ext j (Prod.ext k m)
  have upper (N : ℕ) : r * (6 * ((N:ℝ)+1)^2) ≤ 2*((N:ℝ)+1)^2 + 2*(N+1) := by
    let B := range 3 ×ˢ (range (N+1) ×ˢ range (N+1))
    let F := B.image p
    have card : (F.card : ℝ) = 3*((N:ℝ)+1)^2 := by simp [F,card_image_of_injective _ pinj,B];ring
    have h := hr (show ratio t a F ∈ _ from ⟨F,card_pos.mp (by
      simp [F,card_image_of_injective _ pinj,B]),rfl⟩)
    have l : (2:ℝ)*(N+1)^2 ≤ inside t F := by
      let S := range 2 ×ˢ (range (N+1) ×ˢ range (N+1))
      rw [show (2:ℝ)*(N+1)^2 = S.card by simp [S];ring]
      apply Nat.cast_le.mpr
      refine card_le_card_of_injOn p ?_ pinj.injOn
      rintro ⟨i,j,k⟩ hx
      simp [S] at hx
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(i,j,k),by simp [B];omega,rfl⟩,
        mem_image.mpr ⟨(i+1,j,k),by simp [B];omega,by simp [p,pow_succ',mul_assoc]⟩⟩
    have k : (2:ℝ)*N*(N+1) ≤ inside a F := by
      let S := ({0,2} : Finset ℕ) ×ˢ (range N ×ˢ range (N+1))
      let g (z : ℕ × ℕ × ℕ) := if z.1 = 0 then z else (z.1,z.2.2,z.2.1)
      have gi : Function.Injective g := Function.LeftInverse.injective (g:=g) (by
        rintro ⟨i,j,k⟩;by_cases b : i = 0 <;> simp [g,b])
      rw [show (2:ℝ)*N*(N+1) = S.card by simp [S];ring]
      apply Nat.cast_le.mpr
      refine card_le_card_of_injOn (p ∘ g) ?_ (pinj.comp gi).injOn
      rintro ⟨i,j,k⟩ hx
      simp [S] at hx
      rcases hx with ⟨rfl|rfl,hj,hk⟩
      · exact mem_filter.mpr ⟨mem_image.mpr ⟨(0,j,k),by simp [B];omega,rfl⟩,
          mem_image.mpr ⟨(0,j+1,k),by simp [B];omega,by simp [g,p,pow_succ',mul_assoc]⟩⟩
      · refine mem_filter.mpr ⟨mem_image.mpr ⟨(2,k,j),by simp [B];omega,rfl⟩,
          mem_image.mpr ⟨(2,k,j+1),by simp [B];omega,?_⟩⟩
        change t^2*(a^k*b^(j+1)) = a*(t^2*(a^k*b^j))
        rw [pow_succ' b j,← mul_assoc (a^k), (c.pow_left k).eq]
        unfold b; group
    rw [ratio,card,le_sub_comm,div_le_iff₀ (by positivity)] at h
    linarith
  by_contra! no
  obtain ⟨N,l⟩ := exists_nat_gt (2/(6*r-2))
  rw [div_lt_iff₀ (by linarith)] at l
  have pos : 0 < (N:ℝ)+1 := by positivity
  nlinarith [upper N,mul_pos pos (show 0 < ((N:ℝ)+1)*(6*r-2)-2 by linarith)]
end Cheeger.Four
