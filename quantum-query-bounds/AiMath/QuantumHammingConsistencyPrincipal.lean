module

public import AiMath.QuantumHammingCoefficientDerivatives

@[expose] public section

namespace AiMath.Quantum.Hamming
noncomputable section

/-- The source's CARRIER-REMOVED interior recurrence V=i G† W G, with a variable real lattice
stride h. At h=1 this is exactly the displayed stencil, not a surrogate
transport operator. The actual physical W=SQ has different carrier phases;
its conjugacy by G(up,j)=i^j, G(down,j)=i^(j+1) is a separate missing
physical correspondence. Values at finite endpoints are not claimed. -/
def radialStride (n b h : ℝ) (u : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ := fun x =>
  (beta n b (x-h)*(u (x-h)).1+mu n b (x-h)*(u x).2,
   mu n b x*(u x).1-beta n b x*(u (x+h)).2)

/-- Zeroth-order coin, from the actual coefficients. -/
def coinAt (n b x : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (beta n b x*v.1+mu n b x*v.2,
   mu n b x*v.1-beta n b x*v.2)

/-- Coefficient of the first derivative in D1, obtained by Taylor
expanding the shifts of radialStride. Coefficient-derivative terms have
lower differential order. -/
def firstPrincipal (n b x : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (-beta n b x*v.1,-beta n b x*v.2)

/-- Coefficient of the second derivative in D2, including Taylor's 1/2. -/
def secondPrincipal (n b x : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (beta n b x/2*v.1,-beta n b x/2*v.2)

/-- The full principal part of CD2+D2C+D1² agrees with 2L².
No cancellation or consistency bound is assumed. The terms involving mu
cancel directly, even before using the unit-circle relation. -/
theorem twoStep_secondPrincipal (n b x : ℝ) (v : ℝ × ℝ) :
    coinAt n b x (secondPrincipal n b x v)+
      secondPrincipal n b x (coinAt n b x v)+
      firstPrincipal n b x (firstPrincipal n b x v)=
        (2*(beta n b x)^2*v.1,2*(beta n b x)^2*v.2) := by
  ext <;> simp only [coinAt,firstPrincipal,secondPrincipal,Prod.fst_add,Prod.snd_add] <;> ring

/-- In particular, the normalized actual positive eigenspace has no
unmatched f'' coefficient. Domain assumptions needed for the eigenspace
are proved from n,b,x rather than supplied as abstract coin axioms. -/
theorem actualChi_secondPrincipal {n b x : ℝ} (hr : 0<n-2*x)
    (hb : |b|<n-2*x) :
    let v := (chiUp n b x,chiDown n b x)
    coinAt n b x v=v ∧ v.1^2+v.2^2=1 ∧
    coinAt n b x (secondPrincipal n b x v)+
      secondPrincipal n b x (coinAt n b x v)+
      firstPrincipal n b x (firstPrincipal n b x v)=
        (2*(beta n b x)^2*v.1,2*(beta n b x)^2*v.2) := by
  dsimp
  refine ⟨?_,chi_norm_sq hr hb,twoStep_secondPrincipal _ _ _ _⟩
  ext
  · exact coin_chi_up hr hb
  · exact coin_chi_down hr hb

#print axioms twoStep_secondPrincipal
#print axioms actualChi_secondPrincipal

end
end AiMath.Quantum.Hamming
