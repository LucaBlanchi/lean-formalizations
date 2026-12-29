module

public import Proofs.Padding

@[expose] public noncomputable section

namespace PadicBetti.Covers.Padding

variable {A I : Type} {n : ℕ} (P : I → Fin n → A) (W : I → List (A × Bool))
  (nlarge : 2 ≤ n) (inj : ∀ i j r s, P i r = P j s → i=j ∧ r=s)
  (free : ∀ i x, x ∈ W i → ∀ j r, x.1 ≠ P j r) (red : ∀ i, FreeGroup.IsReduced (W i))

/-- Within L+3 consecutive positions, where L is the length of the core,
two successive letters occur in a single private strip. -/
theorem hit {n L k : ℕ} (hn : 2 ≤ n) (hk : k < n + L + n) :
    ∃ (t : ℕ) (b : Bool) (a : ℕ), t ≤ L+1 ∧ a+1<n ∧
      (k+t)%(n+L+n) = (if b then 0 else n+L) + a ∧
      (k+(t+1))%(n+L+n) = (if b then 0 else n+L) + (a+1) := by
  by_cases f : k+1 < n
  · exact ⟨0,true,k,by omega,f,by simp [Nat.mod_eq_of_lt hk],
      by simp [Nat.mod_eq_of_lt (by omega : k+1<n+L+n)]⟩
  by_cases g : k ≤ n+L
  · refine ⟨n+L-k,false,0,by omega,hn,?_,?_⟩ <;>
      rw [Nat.mod_eq_of_lt (by omega)] <;> simp <;> omega
  by_cases h : k+1 < n+L+n
  · refine ⟨0,false,k-(n+L),by omega,by omega,?_,?_⟩ <;>
      rw [Nat.mod_eq_of_lt (by omega)] <;> simp <;> omega
  · refine ⟨1,true,0,by omega,hn,?_,?_⟩
    · simp [show k+1=n+L+n by omega]
    · rw [show k+(1+1)=1+(n+L+n) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      rfl

theorem read (i : I) (u b : Bool) (a : Fin n) :
    (orientation (pad P W i) u)[(if b then 0 else n+(W i).length)+a.val]? =
      some (P i (index u a),b) := by
  cases b
  · exact back P W i u a
  · simp [front P W i u a]

theorem next_unique {N L a x : ℕ} (hn : 2 ≤ n) (hN : N=n+L+n) (ha : a+1<n)
    (u v b : Bool)
    (h₁ : x%N = (if b then 0 else n+L) + (index (n := n) v (index u ⟨a,by omega⟩)).val)
    (h₂ : (x+1)%N = (if b then 0 else n+L) + (index (n := n) v (index u ⟨a+1,ha⟩)).val) :
    u = v := by
  by_contra e
  have H := Nat.mod_add_mod x N 1
  rw [h₂,h₁] at H
  have flip (r : Fin n) : (index v (index u r)).val = n-1-r.val := by
    cases u <;> cases v <;> simp_all [index]
  rw [flip,flip] at H
  dsimp only at H
  generalize he : (if b then 0 else n+L) = z at H
  have hz : z ≤ n+L := by split at he <;> omega
  by_cases e₁ : z+(n-1-a)+1 < N
  · rw [Nat.mod_eq_of_lt e₁] at H
    omega
  · rw [show z+(n-1-a)+1=N by omega,Nat.mod_self] at H
    omega

include nlarge inj free red in
theorem cancellation (long : ∀ i, 6*((W i).length+2) < n+(W i).length+n) :
    Sixth (pad P W) := by
  constructor
  · intro i
    exact ⟨by rw [length_pad]; omega,cyclic P W nlarge inj free red i⟩
  intro i j u v k l m hk hl hm agree
  have hi : 0 < (pad P W i).length := by omega
  have hj : 0 < (pad P W j).length := by omega
  obtain ⟨t,b,a,ht,ha,h₁,h₂⟩ := hit nlarge (L := (W i).length) (by rwa [← length_pad] : k < _)
  have he : t+1 < m := by
    rw [length_pad] at hm
    have := long i
    omega
  rw [← length_pad P W i] at h₁ h₂
  have e₁ := (agree t (by omega)).symm
  have e₂ := (agree (t+1) he).symm
  rw [h₁] at e₁
  rw [h₂] at e₂
  have w₁ := e₁.trans (read P W i u b ⟨a,by omega⟩)
  have w₂ := e₂.trans (read P W i u b ⟨a+1,ha⟩)
  obtain ⟨rfl,D⟩ := recover P W inj free j v _ (Nat.mod_lt _ hj) i _ b w₁
  obtain ⟨_,D'⟩ := recover P W inj free j v _ (Nat.mod_lt _ hj) j _ b w₂
  rw [← add_assoc] at D'
  have e := next_unique (a:=a) nlarge (length_pad P W j) ha u v b D D'
  subst v
  have back (r : Fin n) : index u (index u r) = r := by
    cases u <;> simp [index,Fin.ext_iff]
    omega
  rw [back] at D
  have mod : k+t ≡ l+t [MOD (pad P W j).length] := h₁.trans D.symm
  exact ⟨rfl,rfl,(Nat.ModEq.add_right_cancel' _ mod).eq_of_lt_of_lt hk hl⟩

end PadicBetti.Covers.Padding
