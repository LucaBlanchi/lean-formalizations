module
public import Proofs.Volume.Pool
public import Proofs.Volume.DiagonalCode
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Words Digits Primrec
open scoped Classical
variable {G : Type} [Group G]

def feeRel (A : Names G) (s : Finset Atom) (C : ℕ) (g : ℕ → Expr) (p : ℕ × ℕ) :=
  ∃ x y : Expr, small s x ∧ p.2 = C * (mass x + mass y) ∧
    value A 2 (g p.1) = lower G ℤ 2 (value A 3 y) + value A 2 x

lemma fee_ce (A : Names G) (s : Finset Atom) (C : ℕ) (g : ℕ → Expr) (pg : Primrec g) :
    CE (feeRel A s C g) := by
  let Z := (ℕ × ℕ) × Expr × Expr
  have x : Primrec (fun a : Z => a.2.1) := fst.comp snd
  have y : Primrec (fun a : Z => a.2.2) := snd.comp snd
  have h := (small_pr s).comp x
  have d := Primrec.eq.comp (snd.comp fst)
    (nat_mul.comp (const C) (nat_add.comp (mass_pr.comp x) (mass_pr.comp y)))
  have e := (zero_test A).comp ((const 2).pair (plus_pr.comp (pg.comp (fst.comp fst))
    (opp_pr.comp (plus_pr.comp (border_pr.comp (const 2) y) x))))
  refine ((basic h).and ((basic d).and e)).ex.of_iff ?_
  intro p
  simp only [value_plus,value_opp,border_value,← sub_eq_add_neg,sub_eq_zero,feeRel,Prod.exists]

lemma bounded_pool (A : Names G) (s : Finset Atom) (B : Bar.C G 2 →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, ∀ x : Expr, small s x → |B (real (value A 2 x))| ≤ C * mass x := by
  obtain ⟨C,h⟩ := (s.finite_toSet.image (fun a => |B (Chain.basis (coords A 2 a))|)).bddAbove
  have e (l : List Atom) (hl : ∀ a ∈ l, a ∈ s) :
      |B (real (expand A 2 l))| ≤ C * l.length := by
    induction l with
    | nil => simp [expand,tally,real]
    | cons a l ih =>
      rw [expand_cons,real_add,map_add,simplex,real_single,List.length_cons,Nat.cast_succ,mul_add,mul_one,add_comm _ C]
      exact (abs_add_le _ _).trans (add_le_add (h (Set.mem_image_of_mem _ (hl a (by simp))))
        (ih fun b hb => hl b (List.mem_cons_of_mem _ hb)))
  refine ⟨C,fun x hx => ?_⟩
  rw [value,real_sub,map_sub,mass,Nat.cast_add,mul_add]
  exact (abs_sub _ _).trans (add_le_add (e _ hx.1) (e _ hx.2))

lemma budget [Group.IsFinitelyPresented G] (A : Names G) (g : ℕ → Expr) (pg : Primrec g)
    (hg : ∀ i, lower G ℤ 1 (value A 2 (g i)) = 0)
    (B : Bar.C G 2 →ₗ[ℝ] ℝ) (M : ℝ) (hb : ∀ z, |B (Bar.bd G 2 z)| ≤ M * ‖z‖) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, |B (real (value A 2 (g i)))| ≤ f i := by
  obtain ⟨s,hs⟩ := pool_fg A
  obtain ⟨C,hC⟩ := bounded_pool A s B
  obtain ⟨N,hN⟩ := exists_nat_gt (max C M)
  obtain ⟨f,pf,hf⟩ := search (fee_ce A s N g pg) (by
    intro i
    obtain ⟨x,hx,y,hy⟩ := hs _ (hg i)
    exact ⟨_,x,y,hx,rfl,hy⟩)
  refine ⟨f,pf,fun i => ?_⟩
  obtain ⟨x,y,hx,e,h⟩ := hf i
  dsimp only at e h
  rw [h,real_add,border_real,map_add,e,Nat.cast_mul,Nat.cast_add,add_comm (mass x : ℝ),mul_add]
  refine (abs_add_le _ _).trans (add_le_add ((hb _).trans ?_) ((hC _ hx).trans ?_))
  · exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hN.le) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (mass_le _ _ _) (by positivity))
  exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hN.le) (by positivity)

end ZeroSeminorm.Vol
