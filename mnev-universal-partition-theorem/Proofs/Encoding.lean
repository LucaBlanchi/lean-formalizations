module

public import Proofs.BlockData
public import Proofs.Quantitative
public import Proofs.Numbering

@[expose] public noncomputable section

namespace Mnev.Table
open Side
variable {X J K : Type} [LinearOrder X] [OrderBot X] [OrderTop X] [Fintype J] [Fintype K]
    {W : Program X J K} {x : X → ℝ} {a : J ⊕ K → Scale}

def vertex (W : Program X J K) (i : Wing (J ⊕ K)) : Vertex X K :=
  match i with
  | none => ⟨level i,A,fun _ => .vertical .eq,fun _ _ => .eq⟩
  | some (j,s) => ⟨level i,s,(data W j).edge s,cyclic s⟩

def encode (W : Program X J K) : Lab X J K → Code X K := Sum.map id (vertex W)

lemma describes (h : Run W x) (a : J ⊕ K → Scale) :
    Describes (vertex W) level x (liftW h.blocks a) (x ⊤) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (_|⟨j,s⟩) <;> rfl
  · rintro (_|⟨j,s⟩)
    · exact iff_of_true rfl rfl
    simp [axial,vertex,liftW,point_x]
  · rintro (_|⟨i,s⟩) (_|⟨j,t⟩) (_|⟨k,u⟩) e f <;>
      simp only [level] at e f
    · exact (dup _ _).symm
    · exact ((height_lt k).ne' f).elim
    · exact ((height_lt j).ne' e).elim
    · exact ((height_lt j).ne' e).elim
    · exact ((height_lt i).ne e).elim
    · exact ((height_lt i).ne e).elim
    · exact ((height_lt j).ne f).elim
    obtain rfl := height_inj e
    obtain rfl := height_inj f
    exact cyclic_eq _ _ _ _ _
  · rintro (_|⟨i,s⟩) (_|⟨j,t⟩) e
    · exact ⟨rfl,by simp⟩
    · exact ((height_lt j).ne' e).elim
    · exact ((height_lt i).ne e).elim
    obtain rfl := height_inj (show height i = height j from e)
    exact directions h _ _ _ _

omit [OrderBot X] [OrderTop X] in
lemma unmarked {b : Option X} {i j : Wing (J ⊕ K)}
    (e : Ordinary W.read (testId J) (.inl b) (.inr i) (.inr j)) (t : level i = level j) :
    Unmarked b ((vertex W i).edge (vertex W j).side) := by
  rcases i with _|⟨i,s⟩ <;> rcases j with _|⟨j,u⟩
  · trivial
  · exact ((height_lt j).ne' t).elim
  · exact ((height_lt i).ne t).elim
  obtain rfl := height_inj (show height i = height j from t)
  rcases i with j|k
  · cases s <;> cases u <;>
      cases hw : (W.rule j).mode <;> simp [vertex,Block.edge,Block.cd,data,Unmarked,Edge.flip,hw]
  cases b with
  | none => cases s <;> cases u <;> simp [vertex,Block.edge,Block.cd,data,Unmarked,Edge.flip]
  | some b =>
    have free (bad : Forbidden s u) : b ≠ (W.test k).s :=
      fun hb => e.avoid ⟨⟨k,rfl,hb.symm⟩,bad⟩
    cases s <;> cases u <;> simp [vertex,Block.edge,Block.cd,data,Unmarked,Edge.flip] <;>
      exact free (by simp [Forbidden])

lemma ordinary (h : Run W x) (d : Drawing level x (liftW h.blocks a) (x ⊤))
    (σ : K → Ordering) (i j k : Lab X J K) (e : Ordinary W.read (testId J) i j k) :
    lookup σ (encode W i) (encode W j) (encode W k) = Signs (h.image a) i j k := by
  have one' {b : Option X} {i j : Wing (J ⊕ K)}
      (t : Ordinary W.read (testId J) (.inl b) (.inr i) (.inr j)) :=
    (describes h a).one_eq d.shadow σ b i j (unmarked t)
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;>
    simp only [lookup,encode,Sum.map_inl,Sum.map_inr,id,Signs,Run.image,diagram,plane,Sum.elim_inl,Sum.elim_inr]
  · cases i <;> cases j <;> cases k <;> simp [tri,horiz,P,I,det]
  · rw [rot]; exact two_eq d.shadow j i k
  · exact two_eq d.shadow i k j
  · exact one' e
  · rw [← rot (horiz x k)]; exact two_eq d.shadow k j i
  · rw [rot]; exact one' e.rot
  · rw [← rot (horiz x k)]; exact one' e.rot.rot
  exact (describes h a).off_eq d.shadow _ _ _

lemma recorded (h : Run W x) (d : Drawing level x (liftW h.blocks a) (x ⊤))
    (σ : K → Ordering) {χ : Lab X J K → Lab X J K → Lab X J K → Ordering}
    (m : Match W (h.image a) σ χ) (z : SimpleAcyclic χ) (i j k : Lab X J K) :
    χ i j k = lookup σ (encode W i) (encode W j) (encode W k) := by
  by_cases e : Ordinary W.read (testId J) i j k
  · rw [m.1 _ _ _ e,ordinary h d σ i j k e]
  have rev (l : K) :
      χ (bar (W.read l)) (aux (testId J l) B) (aux (testId J l) D) = (σ l).swap := by
    rw [z.cyclic,z.reverse,← z.cyclic (bar (W.read l)),m.2 l]
  have yes (l : K) :
      one σ (some (W.read l)) (vertex W (some (testId J l,D)))
        (vertex W (some (testId J l,B))) = σ l := by
    simp [one,vertex,testId,level,data,Block.edge,cross,hit,Program.read,act]
  have no (l : K) :
      one σ (some (W.read l)) (vertex W (some (testId J l,B)))
        (vertex W (some (testId J l,D))) = (σ l).swap := by
    simp [one,vertex,testId,level,data,Block.edge,cross,hit,Program.read,act]
  rcases Ordinary.distinct e with ⟨l,rfl,t⟩|⟨l,rfl,t⟩|⟨l,rfl,t⟩
  · rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (m.2 l).trans (yes l).symm
    exact (rev l).trans (no l).symm
  · rw [z.cyclic]
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (m.2 l).trans (yes l).symm
    exact (rev l).trans (no l).symm
  rw [← z.cyclic (bar (W.read l))]
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (m.2 l).trans (yes l).symm
  exact (rev l).trans (no l).symm

lemma encoded [Fintype X] (h : Run W x) (d : Drawing level x (liftW h.blocks a) (x ⊤))
    {χ : (K → Ordering) → Lab X J K → Lab X J K → Lab X J K → Ordering}
    (m : ∀ σ, Match W (h.image a) σ (χ σ)) (z : ∀ σ, SimpleAcyclic (χ σ)) : Encoded χ := by
  have side : Fintype.card Side = 4 := by decide
  have card : Fintype.card (Lab X J K) =
      Fintype.card X + 1 + (Fintype.card (J ⊕ K) * 4 + 1) := by
    simp only [Lab,E,Label,Wing,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,side]
  let e := (Fintype.orderIsoFinOfCardEq X rfl).symm
  let f := Fintype.equivFin K
  let l := Fintype.equivFin (Lab X J K)
  let code := fun i => number e f (encode W (l.symm i))
  refine ⟨Fintype.card K,Fintype.card X,l,f,code,?_,by omega,?_,?_⟩
  · have aux : Fintype.card (J ⊕ K) = Fintype.card J + Fintype.card K := by simp
    omega
  · intro i v hv
    change number e f (encode W (l.symm i)) = .inr v at hv
    rcases hi : l.symm i with b|j <;> rw [hi] at hv
    · contradiction
    obtain rfl := Sum.inr.inj
      (show Sum.inr (ren e f (vertex W j)) = (Sum.inr v : Code (Fin _) (Fin _)) from hv)
    rcases j with _|⟨j,s⟩
    · change Fintype.card (J ⊕ K) < _
      omega
    change height j < _
    have := height_lt j
    omega
  intro σ i j k
  simp only [code,Equiv.symm_apply_apply,ren_lookup]
  exact recorded h d σ (m σ) (z σ) i j k

end Mnev.Table
