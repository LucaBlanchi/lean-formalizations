module

public import Proofs.ConditionalAverage

/-! A monomial's conditional mean can only depend on blocks containing
at least d of its factors. This proves threshold supermultiplicativity. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Substitution
open Finset
open scoped Classical
variable {A B : Type} [Fintype A] [Fintype B] {q d n : ℕ}
    {f : Cube A → Bool} {g : Cube B → Bool} {ψ : Vec (Cube B)}

def indices (a : Fin n → A × B) (i : A) := univ.filter (fun j => (a j).1 = i)
def localWord (a : Fin n → A × B) (i : A) (y : Cube B) :=
  ∏ j ∈ indices a i,sign (y (a j).2)

omit [Fintype A] [Fintype B] in
theorem local_low (a : Fin n → A × B) (i : A) :
    localWord a i ∈ low B (#(indices a i)+1) :=
  low_prod (indices a i) (fun j y => sign (y (a j).2)) (fun _ => low_bit _)

theorem factor_word (a : Fin n → A × B) (z : Cube A) :
    average ψ (character a) z = ∏ i,inner (condMass ψ (z i)) (localWord a i) := by
  unfold average inner
  rw [Fintype.prod_sum (κ:=fun _ : A => Cube B)]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib]
  apply congrArg (_*·)
  have he := prod_fiberwise (univ : Finset (Fin n)) (fun j => (a j).1)
    (fun j => sign (y (a j).1 (a j).2))
  refine he.symm.trans (prod_congr rfl fun i _ => ?_)
  exact prod_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

omit [Fintype B] in
theorem heavy_bound (a : Fin n → A × B) (hn : n < q*d) :
    #{i | d ≤ #(indices a i)} < q := by
  have eq : ∑ i,#(indices a i) = n := by
    simpa [indices] using (sum_fiberwise (univ : Finset (Fin n)) (fun j => (a j).1) (fun _ => (1:ℕ)))
  by_contra! h
  have h₁ := sum_le_sum (s:=univ.filter (fun i => d ≤ #(indices a i)))
    (f:=fun _ => d) (g:=fun i => #(indices a i)) (fun _ hi => (mem_filter.mp hi).2)
  rw [sum_const,nsmul_eq_mul] at h₁
  exact hn.not_ge ((Nat.mul_le_mul_right d h).trans (h₁.trans
    ((sum_le_sum_of_subset (filter_subset _ univ)).trans_eq eq)))

theorem average_degree (h : dual ψ d) (u : Vec (Cube (A × B))) (hu : u ∈ low _ (q*d)) :
    average ψ u ∈ low A q := by
  induction hu using Submodule.span_induction with
  | zero =>
    convert (low A q).zero_mem using 1
    funext z;simp [average]
  | add u v _ _ a b =>
    convert (low A q).add_mem a b using 1
    funext z;simp [average,mul_add,sum_add_distrib]
  | smul c u _ a =>
    convert (low A q).smul_mem c a using 1
    funext z;simp [average,mul_sum,mul_left_comm]
  | mem u hu =>
    obtain ⟨n,hn,a,rfl⟩ := hu
    let T := univ.filter (fun i => d ≤ #(indices a i))
    let r (i : A) (b : Bool) := inner (condMass ψ b) (localWord a i)
    have e : average ψ (character a) = (∏ i ∈ Tᶜ,r i false) •
        (fun z : Cube A => ∏ i ∈ T,r i (z i)) := by
      funext z
      rw [factor_word,Pi.smul_apply,smul_eq_mul,mul_comm,← prod_mul_prod_compl T]
      apply congrArg (_*·)
      refine prod_congr rfl fun i hi => ?_
      have ht : #(indices a i) < d := by simpa [T] using hi
      have hh := low_mono ht (local_low a i)
      exact (moments h _ hh).trans (moments h _ hh).symm
    rw [e]
    exact (low A q).smul_mem _ (low_mono (heavy_bound a hn)
      (low_prod T (fun i z => r i (z i)) (fun i => unary i (r i))))

theorem lower (f : Cube A → Bool) (g : Cube B → Bool) :
    td f * td g ≤ td (blockCompose f g) := by
  by_contra! h
  obtain ⟨ψ,hψ,hs⟩ := dual_exists g
  obtain ⟨ε,hε,he,e⟩ := td_attained (blockCompose f g)
  obtain ⟨u,hu,hu'⟩ := witness (ampl_L (blockCompose f g) hε) he
  rw [e] at hu
  have hp := average_degree hψ u (low_mono h hu)
  have ht := strict_average hψ (by by_contra! z;rw [Nat.eq_zero_of_le_zero z,mul_zero] at h;omega)
    hs hu'
  obtain ⟨φ,hφ,hf⟩ := dual_exists f
  have hi : 0 < inner φ (average ψ u) := by
    have eq (z : Cube A) : φ z * average ψ u z =
        |φ z| * (sign (f z)*average ψ u z) := by rw [← hf,mul_assoc,← mul_assoc (sign _),sign_mul,one_mul]
    simp only [inner,eq]
    refine sum_pos' (fun z _ => mul_nonneg (abs_nonneg _) (ht z).le) ?_
    obtain ⟨z,hz,hz'⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ z,|φ z| ≠ 0 by rw [hφ.1];norm_num)
    exact ⟨z,hz,mul_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz')) (ht z)⟩
  exact hi.ne' (hφ.2 _ hp)

theorem costs (hf : td f = L₀ f) (hg : td g = L₀ g) {ε : ℝ} (p : 0 ≤ ε) (k : ε < 1/2) :
    td (blockCompose f g) = td f*td g ∧ L₀ (blockCompose f g) = td f*td g ∧
    L (blockCompose f g) ε = td f*td g ∧ Q (blockCompose f g) ε = (td f*td g+1)/2 := by
  have a := lower f g
  have b := upper f g
  rw [← hf,← hg] at b
  have c := td_lower (blockCompose f g) p k
  have d := (ampl_iff p).mp ((phase_iff.mp (exact_L (blockCompose f g))).mono le_rfl p)
  rw [Q_half _ p]
  omega

end ParityComposition.Substitution
