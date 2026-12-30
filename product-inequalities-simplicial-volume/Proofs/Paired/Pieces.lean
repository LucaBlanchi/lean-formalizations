module
public import Proofs.Paired.Induction

@[expose] public noncomputable section
namespace ProductVolume.Singular.Paired
open Function
open scoped Classical

variable {K : Family} {n : ℕ}

theorem pieces (x : C K (n+1)) (h : bd K n x = 0) :
    ∃ l : List (ℝ × ℕ × C K (n+1)),
      (∀ t ∈ l, 0 < t.1 ∧ glued K n t.2.1 t.2.2) ∧
      (l.map (fun t => t.1 • t.2.2)).sum = x ∧
      (l.map (fun t => t.1 * (t.2.1:ℝ))).sum = ‖x‖ := by
  let T := ℝ × ℕ × C K (n+1)
  let P (v : C K (n+1)) (d : ℝ) :=
    ∃ l : List T, (∀ t ∈ l, 0 < t.1 ∧ glued K n t.2.1 t.2.2) ∧
      (l.map (fun t => t.1 • t.2.2)).sum = v ∧
      (l.map (fun t => t.1 * (t.2.1:ℝ))).sum = d
  refine induction_on_cycles P ⟨[],by simp⟩ ?_ ?_ x h
  · rintro u v d r c hc ⟨l,hl,rfl,rfl⟩ ⟨m,hm,rfl,rfl⟩
    let scale : T → T := fun t => (c*t.1,t.2)
    refine ⟨l ++ m.map scale,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with h'|h'
      · exact hl t h'
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h'
        exact ⟨mul_pos hc (hm z hz).1,(hm z hz).2⟩
    · simp [scale,List.map_map,Function.comp_def,mul_smul, List.smul_sum]
    · simp [scale,List.map_map,Function.comp_def,mul_assoc]
      conv_rhs => rw [← smul_eq_mul, List.smul_sum]
      simp [Function.comp_def]
  · intro l u g _
    exact ⟨[(1,l,u)],by simp [g]⟩

end ProductVolume.Singular.Paired
