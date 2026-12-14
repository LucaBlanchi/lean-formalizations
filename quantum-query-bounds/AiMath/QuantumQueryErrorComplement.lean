module

public import AiMath.QuantumQueryTargets

@[expose] public section
namespace AiMath.Quantum

/-- Swapping the two outcomes changes only the Boolean output label. -/
theorem quantumFeasibleErrors_complement (n q : ℕ) (f : Cube n→Bool) :
    quantumFeasibleErrors n q (fun x=>!f x)=quantumFeasibleErrors n q f := by
  have hswap (g : Cube n→Bool) : quantumFeasibleErrors n q g⊆
      quantumFeasibleErrors n q (fun x=>!g x) := by
    rintro e ⟨he,m,r,hm,hr,ψ,hψ,G,herr⟩
    let G' : BinaryInstrument (QueryWorkspace n m) :=
      ⟨G.one,G.zero,by rw [add_comm,G.complete]⟩
    refine ⟨he,m,r,hm,hr,ψ,hψ,G',fun x=>?_⟩
    have hh:=herr x
    cases hx : g x <;> simpa [G',hx] using hh
  apply Set.Subset.antisymm
  · simpa only [Bool.not_not] using hswap (fun x=>!f x)
  · exact hswap f

 theorem quantumError_complement (n q : ℕ) (f : Cube n→Bool) :
    quantumError n q (fun x=>!f x)=quantumError n q f := by
  unfold quantumError
  rw [quantumFeasibleErrors_complement]

#print axioms quantumError_complement
end AiMath.Quantum
