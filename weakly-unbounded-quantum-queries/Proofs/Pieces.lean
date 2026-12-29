module

public import Proofs.WindowPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The magnitudes of the mask components depend on neither label tuple. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} {W : Type} [Fintype W] (L : Form V)


structure Pieces (r s q : ℕ) (V W : Type) [Fintype V] [Fintype W] [AddCommGroup V] where
  z : W → Late s V
  G : Gate W
  c : (Fin r → V) → Free r V → W → ℝ
  u : Free r V → ℝ
  size_of : ∀ a i j, c a i j ≠ 0 → used (z j) + mass i ≤ q
  lengths : ∀ a i, Real.sqrt (inner (c a i) (c a i)) = u i
  norm : ∑ i, u i^2 = 1

def branch (P : Pieces r s q V W) (a : Fin r → V) (x : Late s V) (i : Free r V) :=
  P.G.act (modulate L P.z (P.c a i) x)

theorem factor {v : Cube (Addr r s V) → W → ℝ} (h : Batch (Addr r s V) W q v) :
    ∃ P : Pieces r s q V W, ∀ a x b,
      v (sample L a x b) = ∑ i, sign ((masks (Fin r) V).dot i b) • branch L P a x i := by
  obtain ⟨u,p,G,hu,he⟩ := h
  choose z m hm hp using fun j => read_path L (p j)
  let c := fun (a : Fin r → V) j => phase (p j) (sample L a 0 0)*u j
  let t (i) := Real.sqrt (inner (slice m u i) (slice m u i))
  refine ⟨⟨z,G,fun a => slice m (c a),t,?_,?_,?_⟩,?_⟩
  · intro a i j hj
    by_cases h : m j=i
    · exact h ▸ hm j
    simp [slice,h] at hj
  · intro a i
    unfold t
    apply congrArg Real.sqrt
    unfold inner
    refine sum_congr rfl fun j _ => ?_
    by_cases h : m j = i
    · simp only [slice,ite_eq_left h,c,mul_mul_mul_comm (phase _ _) (u _),phase_sq,one_mul]
    simp [slice,h]
  · simp only [t,Real.sq_sqrt (inner_pos _),slice_norm,hu]
  intro a x b
  let f (i) := sign ((masks (Fin r) V).dot i b)
  let g (i) := modulate L z (slice m (c a) i) x
  change v _ = ∑ i, f i • G.act (g i)
  rw [he,← show G.act (∑ i, f i • g i) = ∑ i, f i • G.act (g i) by
    rw [map_sum];exact sum_congr rfl fun _ _ => map_smul _ _ _]
  apply congrArg G.act
  ext j
  rw [hp]
  simp [Finset.sum_apply,f,g,modulate,slice,atom,c]
  ring

def pairSum (P Q : Pieces r s q V W) (a : Fin r → V) (i j : Free r V) : ℝ :=
  ∑ x, tri L (later a) x * inner (branch L P a x i) (branch L Q a x j)

theorem rank_bound (P Q : Pieces r s q V W) (a : Fin r → V) (i j : Free r V)
    (h : 6*s ≤ Fintype.card V) :
    pairSum L P Q a i j * 2^(2*s) ≤
      2^q*(2*Fintype.card (Late s V))*(P.u i*Q.u j)/2^mass i := by
  by_cases hu : ∃ w, P.c a i w ≠ 0
  · obtain ⟨k,hk⟩ := hu
    have H := P.size_of a i k hk
    have hy (w) (hw : P.c a i w ≠ 0) : P.z w ∈ short (q-mass i) (Fin s) V := by
      have hh := P.size_of a i w hw
      simpa [short,used,size] using (show used (P.z w) ≤ q-mass i by omega)
    have hl := sparse_correlation L P.G Q.G (P.c a i) (Q.c a j) P.z Q.z hy (later_inj a)
    rw [P.lengths,Q.lengths] at hl
    have hb := short_bound (I:=Fin s) (V:=V) (q:=q-mass i) (by rwa [Fintype.card_fin])
    rw [Fintype.card_fin] at hb
    have hp : 0 ≤ P.u i := by rw [←P.lengths a];positivity
    have hq : 0 ≤ Q.u j := by rw [←Q.lengths a];positivity
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have he : (Fintype.card (Late s V):ℝ) = (Fintype.card (Fin s → V):ℝ)^2 := by
      rw [Fintype.card_prod,Nat.cast_mul,sq]
    rw [he]
    have eq : (2:ℝ)^q = 2^(q-mass i)*2^mass i := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
    rw [eq]
    exact (by have hg := mul_le_mul_of_nonneg_right hb
                (show 0 ≤ (P.u i*Q.u j)*(Fintype.card (Fin s → V):ℝ)*2^mass i by positivity)
              linarith only [hg])
  push Not at hu
  have he : P.c a i = 0 := funext hu
  rw [←P.lengths a,he]
  have ez (x) : modulate L P.z 0 x = 0 := by ext;simp [modulate]
  simp [pairSum,branch,he,ez,inner]

end WeakQueries.Window
