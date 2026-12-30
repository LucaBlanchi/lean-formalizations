module

public import Proofs.SevenRep

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

open Matrix ProfiniteFibres.Affine

def back (v : Four → ℤ) : RankFour := (.ofAdd (v ∘ Sum.inl),.ofAdd (v ∘ Sum.inr))

lemma back_vector (x : RankFour) : back (vector x) = x := rfl

lemma vector_mul (x y : RankFour) : vector (x*y) = vector x + vector y := by
  funext i; cases i <;> rfl

lemma vector_pow (x : RankFour) (n : ℕ) : vector (x ^ n) = (n:ℤ) • vector x := by
  funext i; cases i <;> simp [vector]

abbrev Mat := Matrix Four Four ℤ

lemma represent (f : RankFour →* RankFour) :
    ∃ M : Mat, ∀ x, M *ᵥ vector x = vector (f x) := by
  let g : (Four → ℤ) →+ (Four → ℤ) := AddMonoidHom.mk' (fun v => vector (f (back v))) (by
    intro x y
    rw [show back (x+y) = back x * back y from rfl,map_mul,vector_mul])
  exact ⟨LinearMap.toMatrix' g.toIntLinearMap,fun x => LinearMap.toMatrix'_mulVec _ _⟩

lemma product {F G : RankFour →* RankFour} {M N : Mat}
    (hM : ∀ x, M *ᵥ vector x = vector (F x)) (hN : ∀ x, N *ᵥ vector x = vector (G x)) (x) :
    (M * N) *ᵥ vector x = vector (F (G x)) := by rw [← mulVec_mulVec,hN,hM]

lemma det_ne {F G : RankFour →* RankFour} {M : Mat}
    (hM : ∀ x, M *ᵥ vector x = vector (F x)) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x, F (G x) = x ^ n) : M.det ≠ 0 := by
  obtain ⟨N,hN⟩ := represent G
  have he : M * N = (n:ℤ) • (1 : Mat) := by
    apply ext_iff_mulVec.mpr
    intro v; obtain ⟨x,rfl⟩ := vector_surj v
    rw [product hM hN,h,vector_pow,smul_mulVec,one_mulVec]
  intro e
  have hd := congrArg Matrix.det he
  rw [det_mul,e,zero_mul,det_smul,det_one,mul_one] at hd
  exact pow_ne_zero _ (by exact_mod_cast hn : (n:ℤ) ≠ 0) hd.symm

def Unimodular (a : MulAut RankFour) :=
  ∃ M : Mat, M.det = 1 ∧ ∀ x, M *ᵥ vector x = vector (a x)

lemma unimodular {B : Type} [Group B] {ρ : ℕ → B →* MulAut RankFour}
    (h : Machine.Blocks ρ) (i : ℕ) (b : B) : Unimodular (ρ i b) := by
  obtain ⟨M,hd,hm⟩ := four_rep h i
  exact ⟨M b,hd b,fun x => funext (fun k => congrArg (fun m => m k ()) (hm b x))⟩

lemma drop_scalars {F G : RankFour →* RankFour} {r : ℕ} (hr : r ≠ 0)
    (h : ∀ x, F (G x) = x ^ r) {a b : MulAut RankFour}
    (ha : Unimodular a) (hb : Unimodular b) {m n : ℕ} (hm : m ≠ 0)
    (he : ∀ x, F (a x) ^ m = b (F x) ^ n) : ∀ x, F (a x) = b (F x) := by
  obtain ⟨A,hA,hA'⟩ := ha
  obtain ⟨B,hB,hB'⟩ := hb
  obtain ⟨M,hM⟩ := represent F
  have e : (m:ℤ) • (M * A) = (n:ℤ) • (B * M) := by
    apply ext_iff_mulVec.mpr
    intro v; obtain ⟨x,rfl⟩ := vector_surj v
    rw [smul_mulVec,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,hA',hM,hM,hB',
      ← vector_pow,← vector_pow,he]
  have hd := congrArg Matrix.det e
  rw [det_smul,det_smul,det_mul,det_mul,hA,hB,mul_one,one_mul] at hd
  have hp := mul_right_cancel₀ (det_ne hM hr h) hd
  have em : m = n := Nat.pow_left_injective (n:=Fintype.card Four) (by decide)
    (by exact_mod_cast hp)
  subst n
  exact fun x => pow_left_injective hm (he x)

end ProfiniteFibres.Dilation
