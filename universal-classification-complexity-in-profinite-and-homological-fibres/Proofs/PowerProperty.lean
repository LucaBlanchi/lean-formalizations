module

public import Proofs.ScaleEdge

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {A M : Type} [CommGroup A] [AddCommGroup M] {n : ℕ}

def Power (A M : Type) [CommGroup A] [AddCommGroup M] (r : ℕ) :=
  ∀ n : ℕ, ∀ f : Raw A M, Cycle n f →
    (∀ m : ℕ, Exact n (raised m f - m^n • f)) ∧ (r < n → Exact n f)

lemma base_degree {f : Raw A M} (h : Cycle 0 f) (m : ℕ) :
    Exact 0 (raised m f - m^0 • f) := by
  have he : raised m f = f := by
    apply (h.1.res _).eq h.1
    rintro (_|⟨x,l⟩) hl
    · simp at hl
    simp at hl; subst l
    have hh := congrFun h.eq [x^m,x]
    simp only [d_cons,d_nil,head,Pi.zero_apply,sub_zero,sub_eq_zero] at hh
    exact hh.symm
  rw [he,pow_zero,one_nsmul,sub_self]; exact Exact.zero

lemma point_power [Subsingleton A] : Power A M 0 := by
  intro n f hf
  cases n with
  | zero => exact ⟨base_degree hf,fun h => (Nat.lt_irrefl _ h).elim⟩
  | succ n =>
    have hp : Exact (n+1) f := by
      refine ⟨head 1 f,hf.1.took _,?_,hf.1 _ (by simp),?_⟩
      · intro a
        have ha : (a * ·) = (id : A → A) := funext fun _ => Subsingleton.elim _ _
        rw [ha]; exact res_id (head 1 f)
      have e := congrArg (head 1) hf.eq
      rw [head_d,head_zero,sub_eq_zero] at e
      exact e.symm
    exact ⟨fun m => (hp.restr _).sub (hp.smul _),fun _ => hp⟩

lemma product_power {r : ℕ} (h : Power A M r) : Power (Pair A) M (r+1) := by
  intro n f hf
  cases n with
  | zero => exact ⟨base_degree hf,fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ n =>
    obtain ⟨a,b⟩ := h (n+1) _ (hf.restr (B A))
    obtain ⟨c,e⟩ := h n _ (cycle_edge hf)
    refine ⟨?_,fun h => two_tests hf (b (by omega)) (e (by omega))⟩
    intro m
    apply two_tests ((hf.restr (powMonoidHom m)).sub (hf.smul (m^(n+1))))
    · change Exact _ (res _ (raised m f - m^(n+1) • f))
      rw [map_sub,map_nsmul,restrict_raised]
      exact a m
    change Exact _ (edge (raised m f - m^(n+1) • f))
    rw [edge_difference,edge_raised,pow_succ,mul_nsmul]
    have he := (edge_count hf m).restr (powMonoidHom m)
    rw [map_sub,map_nsmul] at he
    have he' := (c m).smul m
    rw [nsmul_sub] at he'
    exact he.trans he'

end ProfiniteFibres.Ordinary
