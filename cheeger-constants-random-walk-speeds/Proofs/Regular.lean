module
public import Proofs.Tree
@[expose] public section
noncomputable section
namespace Cheeger
open Finset
variable {G : Type} [Group G]

open Classical Stacks
namespace Regular
variable {d : ℕ}

def R {d : ℕ} (_ _ : Fin d) : Prop := False
def group (d : ℕ) := Subgroup.closure (Set.range (toggle (R (d := d))))
def edge (i : Fin d) : group d := ⟨toggle R i, Subgroup.subset_closure ⟨i,rfl⟩⟩
def edges (d : ℕ) := univ.image (edge (d := d))
def start (g : group d) := g.val (zeroStore (Fin d))

theorem reach (g : group d) : reachable R (start g) := by
  let ok (w : Equiv.Perm (Store (Fin d))) := ∀ s, reachable R s → reachable R (w s)
  have comp {u v} (h : ok u) (k : ok v) : ok (u*v) := fun s e => h _ (k _ e)
  have hh : ok g.val ∧ ok g.val⁻¹ := by
    have hg := g.property
    unfold group at hg
    generalize g.val = w at hg ⊢
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [inv_eq_of_mul_eq_one_right (invol R i)]
      exact ⟨fun _ h => after h i,fun _ h => after h i⟩
    | one => exact ⟨fun _ h => h,fun _ h => h⟩
    | mul x y _ _ h k => rw [mul_inv_rev]; exact ⟨comp h.1 k.1,comp k.2 h.2⟩
    | inv x _ h => rw [inv_inv]; exact ⟨h.2,h.1⟩
  exact hh.1 _ ⟨[],rfl⟩

theorem top (i : Fin d) : pops R (start (edge i)) i :=
  pushed (s := zeroStore (Fin d)) (by simp [pops,zeroStore])

theorem inj : Function.Injective (edge (d := d)) := by
  intro i j e
  have hi := top i
  rw [e] at hi
  by_contra hn
  exact both (fun _ _ h => h) (reach _) hi (top j) hn

theorem rev (s : group d) (hs : s ∈ edges d) : s*s = 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  exact Subtype.ext (invol R i)

theorem good : GoodMark (edges d) := by
  refine ⟨?_,fun s m => by rw [inv_eq_of_mul_eq_one_right (rev s m)]; exact m,?_⟩
  · intro hm
    obtain ⟨i,_,e⟩ := mem_image.mp hm
    have hi := top i
    rw [e] at hi
    change pops R (zeroStore _) i at hi
    simp [pops,zeroStore] at hi
  apply top_unique
  let H := Subgroup.closure (edges d : Set (group d))
  intro w _
  have hw : w.val ∈ H.map (group d).subtype := by
    refine (show group d ≤ H.map (group d).subtype from ?_) w.property
    unfold group
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨edge i,Subgroup.subset_closure (mem_image_of_mem edge (mem_univ i)),rfl⟩
  obtain ⟨v,hv,e⟩ := hw
  exact (show v = w from Subtype.ext e) ▸ hv

theorem size (d : ℕ) : (edges d).card = d := by
  rw [edges,card_image_of_injective _ inj,card_univ,Fintype.card_fin]


def pop (i : Fin d) (g : group d) : ℝ := if pops R (start g) i then 1 else 0

theorem bound (F : Finset (group d)) : ((edges d).card - (2 : ℝ)) * F.card ≤ cost (edges d) F := by
  have p (i : Fin d) (g : group d) : 0 ≤ pop i g := by unfold pop; split <;> simp
  have q (i : Fin d) (g : group d) : 1 ≤ pop i g + pop i (edge i * g) := by
    by_cases h : pops R (start g) i
    · exact le_add_of_le_of_nonneg (by simp [pop,h]) (p i _)
    have h' : pops R (start (edge i * g)) i := pushed h
    simp [pop,h,h']
  have b (g : group d) : ∑ i : Fin d, (pop i g + pop i g) ≤ 2 := by
    have one : (univ.filter fun i => pops R (start g) i).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra hn
      exact both (fun _ _ h => h) (reach _) (mem_filter.mp hi).2 (mem_filter.mp hj).2 hn
    rw [sum_add_distrib]
    simp only [pop,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have := Nat.cast_le (α := ℝ) |>.mpr one
    push_cast at this; linarith
  have h : ∑ s ∈ edges d, inside s F ≤ 2 * F.card := by
    rw [edges,sum_image inj.injOn]
    refine le_trans (sum_le_sum (fun i _ => count_edges (edge i) F _ _ (p i) (p i) (q i))) ?_
    rw [sum_comm]
    exact (sum_le_sum (fun g (_ : g ∈ F) => b g)).trans (by simp [mul_comm])
  linarith [costs (edges d) F]

end Regular

theorem Realized.tree (k : ℕ) : Realized (k+2) k := by
  by_cases hk : k = 0
  · subst k; simpa using Realized.zero 2
  refine ⟨Regular.group (k+2),inferInstance,Regular.edges (k+2),Regular.good,Regular.size _,?_⟩
  simpa [Regular.size] using tree_sharp (S := Regular.edges (k+2)) Regular.rev
    (by rw [Regular.size]; omega) Regular.bound

end Cheeger
