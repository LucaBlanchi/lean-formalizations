module

public import Proofs.Homotopy
public import Proofs.Local

@[expose] public section

open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain
variable {K : Family} {n p : ℕ}

def alternating (h : Co K n) : Co K n := h.comp (alt K n)

theorem alt_closed (h : Co K n) (hc : Closed h) : Closed (alternating h) := by
  intro x
  rw [alternating,LinearMap.comp_apply,← bd_alt]
  exact hc _

theorem alt_bound (h : Co K n) (hb : BoundedBy h 1) : BoundedBy (alternating h) 1 := by
  intro x
  rw [alternating,LinearMap.comp_apply,← Real.norm_eq_abs]
  refine (Chain.bound (K := 1) ?_ _).trans ?_
  · intro a; rw [Real.norm_eq_abs]; exact hb _
  · rw [one_mul]; exact alt_norm _

theorem alt_perm (x : K.obj n) (τ : Perm (Fin n)) :
    alt K n (basis (K.res x τ)) = sgn τ • alt K n (basis x) := by
  rw [alt_basis,alt_basis,smul_comm (sgn τ)]
  conv_rhs => arg 2; rw [Finset.smul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ ?_
  intro σ
  change _ = sgn τ • (sgn (τ * σ) • basis (K.res x (τ * σ)))
  have ht : sgn τ * sgn τ = 1 := by
    rw [← sq,← sq_abs,sgn_abs,one_pow]
  rw [K.compose,sgn_mul,smul_smul,← mul_assoc,ht,one_mul]
  rfl

theorem eval_perm (h : Co K n) (x : K.obj n) (τ : Perm (Fin n)) :
    alternating h (basis (K.res x τ)) = sgn τ * alternating h (basis x) := by
  simp only [alternating,LinearMap.comp_apply,alt_perm,map_smul,smul_eq_mul]

theorem eval_swap (h : Co K n) (x : K.obj n) (i j : Fin n) (hne : i ≠ j) :
    alternating h (basis (K.res x (swap i j))) = - alternating h (basis x) := by
  simp only [alternating,LinearMap.comp_apply,alt_swap x i j hne,map_neg]

def evaluate (h : Co K (p+1)) (x : K.obj n) (u : Fin (p+1) ↪ Fin n)
    (σ : Perm (Fin n)) : ℝ := h (basis (K.res x (σ ∘ u)))

theorem eval_local (h : Co K (p+1)) (x : K.obj n) (u : Fin (p+1) ↪ Fin n)
    (σ τ : Perm (Fin n)) (k : ∀ i ∈ univ.map u, σ i = τ i) :
    evaluate h x u σ = evaluate h x u τ := by
  have : σ ∘ u = τ ∘ u := funext fun i => k (u i) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  rw [evaluate,evaluate,this]

theorem eval_alt (h : Co K (p+1)) (x : K.obj n) (u : Fin (p+1) ↪ Fin n)
    (σ : Perm (Fin n)) (i j : Fin n) (hi : i ∈ univ.map u) (hj : j ∈ univ.map u)
    (hne : i ≠ j) :
    evaluate (alternating h) x u (σ * swap i j) = - evaluate (alternating h) x u σ := by
  obtain ⟨a,_,rfl⟩ := mem_map.mp hi
  obtain ⟨b,_,rfl⟩ := mem_map.mp hj
  have e : (σ * swap (u a) (u b)) ∘ u = (σ ∘ u) ∘ swap a b := by
    funext l
    simp [swap_apply_def, u.injective.eq_iff]; split_ifs <;> rfl
  rw [evaluate,evaluate,e,← K.compose,eval_swap _ _ _ _ (ne_of_apply_ne u hne)]

theorem insert_slot (u : Fin (p+1) ↪ Fin n) (i : Fin (p+1)) (j : Fin n)
    (hj : j ∉ univ.map u) :
    ((Fin.cons j u : Fin (p+2) → Fin n) ∘ i.succ.succAbove) ∘ i.cycleRange =
    swap (u i) j ∘ u := by
  funext l
  have z : u l ≠ j := by
    intro he; exact hj (mem_map.mpr ⟨l,mem_univ _,he⟩)
  simp only [Function.comp_apply, Fin.succAbove_cycleRange]
  by_cases e : l = i
  · subst l; simp
  rw [swap_apply_of_ne_of_ne (by simp) (by simpa using e), Fin.cons_succ,
    swap_apply_of_ne_of_ne (u.injective.ne e) z]

theorem eval_closed (h : Co K (p+1)) (hc : Closed h)
    (x : K.obj n) (u : Fin (p+1) ↪ Fin n)
    (σ : Perm (Fin n)) (j : Fin n) (hj : j ∉ univ.map u) :
    (∑ i ∈ univ.map u, evaluate (alternating h) x u (σ * swap i j)) =
      evaluate (alternating h) x u σ := by
  let v : Fin (p+2) → Fin n := Fin.cons j u
  let z := K.res x (σ ∘ v)
  have he := alt_closed h hc (basis z)
  rw [bd_basis,map_sum,Fin.sum_univ_succ, map_smul,Fin.val_zero,pow_zero,one_smul] at he
  have base : K.res z (0 : Fin (p+2)).succAbove = K.res x (σ ∘ u) := by
    unfold z
    rw [K.compose]
    congr 1
  have term (i : Fin (p+1)) :
      alternating h ((-1 : ℝ) ^ i.succ.val • basis (K.res z i.succ.succAbove)) =
      - evaluate (alternating h) x u (σ * swap (u i) j) := by
    have e : (σ * swap (u i) j) ∘ u = ((σ ∘ v) ∘ i.succ.succAbove) ∘ i.cycleRange := by
      change σ ∘ (swap (u i) j ∘ u) = _
      rw [← insert_slot u i j hj]; rfl
    unfold z
    rw [evaluate,e,K.compose,← K.compose x ((σ ∘ v) ∘ i.succ.succAbove),eval_perm]
    simp [sgn,Fin.sign_cycleRange,pow_succ]
  rw [base,sum_congr rfl (fun i _ => term i),sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero] at he
  rw [sum_map]; exact he.symm

theorem eval_face (h : Co K (p+1)) (hc : Closed h) (hb : BoundedBy h 1)
    (x : K.obj n) (u : Fin (p+1) ↪ Fin n) :
    Face (univ.map u) (evaluate (alternating h) x u) :=
  ⟨eval_local _ x u, eval_alt h x u, eval_closed h hc x u,fun _ => alt_bound h hb _⟩

end
end ProductVolume.Singular
