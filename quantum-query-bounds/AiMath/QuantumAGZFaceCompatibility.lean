module

public import AiMath.QuantumAGZNeedles

@[expose] public section

namespace AiMath.Quantum

private theorem boolPair_third (a b : Bool×Bool) : ∃c : Bool×Bool,c≠a ∧c≠b := by
  obtain ⟨a₁,a₂⟩ := a
  obtain ⟨b₁,b₂⟩ := b
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

/-- An intersection of two coordinate faces has a point outside any two
specified exceptions, provided there are two other free coordinates. -/
theorem face_intersection_avoids_two {n : ℕ} (i j k l : Fin n)
    (hji : j≠i) (hki : k≠i) (hkj : k≠j)
    (hli : l≠i) (hlj : l≠j) (hlk : l≠k)
    (b d : Bool) (p r : Cube n) :
    ∃x : Cube n,x i=b ∧x j=d ∧x≠p ∧x≠r := by
  obtain ⟨v,hvp,hvr⟩ := boolPair_third (p k,p l) (r k,r l)
  let x : Cube n := fun h=>if h=i then b else if h=j then d else if h=k then v.1 else if h=l then v.2 else false
  have hxi : x i=b := by simp [x]
  have hxj : x j=d := by simp [x,hji]
  have hxk : x k=v.1 := by simp [x,hki,hkj]
  have hxl : x l=v.2 := by simp [x,hli,hlj,hlk]
  refine ⟨x,hxi,hxj,?_,?_⟩
  · intro he
    exact hvp (Prod.ext (hxk.symm.trans (congrFun he k)) (hxl.symm.trans (congrFun he l)))
  · intro he
    exact hvr (Prod.ext (hxk.symm.trans (congrFun he k)) (hxl.symm.trans (congrFun he l)))

 theorem two_free_coordinates {n : ℕ} (hn : 4≤n) (i j : Fin n) (hji : j≠i) :
    ∃k l : Fin n,k≠i ∧k≠j ∧l≠i ∧l≠j ∧l≠k := by
  let rest : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hc : rest.card=n-2 := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem (by simp [hji]),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp (show 1<rest.card by rw [hc]; omega)
  have hk' : k≠j ∧k≠i := by simpa [rest] using hk
  have hl' : l≠j ∧l≠i := by simpa [rest] using hl
  exact ⟨k,l,hk'.2,hk'.1,hl'.2,hl'.1,Ne.symm hkl⟩

/-- AGZ's restriction-orientation compatibility is genuinely combinatorial:
for n≥4 any two exceptional coordinate faces have the same baseline value. -/
theorem faceNeedle_baselines_agree {n : ℕ} (hn : 4≤n) (f : Cube n→Bool)
    (i j : Fin n) (hji : j≠i) (b d c e : Bool)
    (hfacei : FaceNeedle f i b c) (hfacej : FaceNeedle f j d e) : c=e := by
  obtain ⟨p,hpi,hp⟩ := hfacei
  obtain ⟨r,hrj,hr⟩ := hfacej
  obtain ⟨k,l,hki,hkj,hli,hlj,hlk⟩ := two_free_coordinates hn i j hji
  obtain ⟨x,hxi,hxj,hxp,hxr⟩ := face_intersection_avoids_two i j k l hji hki hkj hli hlj hlk b d p r
  exact faceNeedle_baselines_agree_at p r hp hr x hxi hxj hxp hxr

#print axioms faceNeedle_baselines_agree
end AiMath.Quantum
