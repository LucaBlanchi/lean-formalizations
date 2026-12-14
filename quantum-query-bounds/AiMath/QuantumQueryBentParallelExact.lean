module

public import AiMath.QuantumQuerySimplexParallel
public import AiMath.QuantumQueryBentParallelLower

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

/-- The actual simplex algorithm attains the bent lower bound at q=n−1. -/
theorem parallelError_bent_upper_one_missing {n : ℕ} (hn : 0<n) (f : Cube n→Bool)
    (hflat : (fourier (fun x=>bitSign (f x)) ∅)^2=1/(2:ℝ)^n) :
    parallelError n (n-1) f≤1/(2*((2:ℝ)^n+1)) := by
  let B:=positiveSignClass f
  let a : ℝ:=B.card
  let b : ℝ:=Bᶜ.card
  let N : ℝ:=(2:ℝ)^n
  have hN : 1<N := by dsimp [N]; exact_mod_cast Nat.one_lt_pow hn.ne' (by omega : 1<2)
  have hs : a+b=N := by
    have hh:=Finset.card_add_card_compl B
    dsimp [a,b,N]
    exact_mod_cast (show B.card+Bᶜ.card=2^n by simpa [Cube] using hh)
  have hsq : a^2+b^2=N*(N+1)/2:=bent_class_square_sum f hflat
  have hs2 : (a+b)^2=N^2:=congrArg (fun x:ℝ=>x^2) hs
  have hab : a*b=N*(N-1)/4 := by nlinarith only [hs2,hsq]
  have hp : 0<a*b := by rw [hab]; positivity
  have ha0 : 0≤a := by dsimp [a]; positivity
  have hb0 : 0≤b := by dsimp [b]; positivity
  have ha : 0<a := by nlinarith
  have hb : 0<b := by nlinarith
  have hacard : (0:ℝ)<B.card := ha
  have hbcard : (0:ℝ)<Bᶜ.card := hb
  have hB : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hacard)
  have hBc : Bᶜ.Nonempty := Finset.card_pos.mp (by exact_mod_cast hbcard)
  have hu:=parallelError_simplex_upper n hn Bᶜ hBc (by simpa using hB)
  have hf : (fun x=>decide (x∈Bᶜ))=f := by
    funext x
    cases hx : f x <;> simp [B,positiveSignClass,hx]
  rw [hf] at hu
  have herr : (Bᶜ.card:ℝ)*((Bᶜ)ᶜ.card:ℝ)/
      (((2:ℝ)^n-1)*((Bᶜ.card:ℝ)^2+((Bᶜ)ᶜ.card:ℝ)^2))=1/(2*(N+1)) := by
    simp only [compl_compl]
    change b*a/((N-1)*(b^2+a^2))=1/(2*(N+1))
    rw [mul_comm b a,add_comm (b^2) (a^2),hab,hsq]
    field_simp [show N≠0 by linarith,show N-1≠0 by linarith,show N+1≠0 by linarith]
    <;>ring
  rw [herr] at hu
  exact hu

/-- Exact error for every bent truth table at the one-missing-character
budget, established for the literal simultaneous bit-query optimum. -/
theorem parallelError_bent_exact_one_missing {n : ℕ} (hn : 0<n) (f : Cube n→Bool)
    (hflat : ∀S,(fourier (fun x=>bitSign (f x)) S)^2=1/(2:ℝ)^n) :
    parallelError n (n-1) f=1/(2*((2:ℝ)^n+1)) := by
  exact le_antisymm (parallelError_bent_upper_one_missing hn f (hflat ∅))
    (parallelError_bent_lower (by omega) f hflat)

 theorem parallelError_symmetricBent_exact_one_missing (n : ℕ) (hn : 0<n) (heven : Even n) :
    parallelError n (n-1) (symmetricBentFunction n)=1/(2*((2:ℝ)^n+1)) :=
  parallelError_bent_exact_one_missing hn (symmetricBentFunction n)
    (symmetricBentFunction_flat heven)

#print axioms parallelError_bent_exact_one_missing
end AiMath.Quantum
