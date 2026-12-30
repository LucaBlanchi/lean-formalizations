module

public import Proofs.Table
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Mnev.Table
variable {X Y K H : Type} [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) (f : K ≃ H)

def renEdge : Edge X K → Edge Y H
  | .vertical dz => .vertical dz
  | .slope dx i probe => .slope dx (e i) (probe.map f)

def ren (v : Vertex X K) : Vertex Y H :=
  ⟨v.rank,v.side,fun i => renEdge e f (v.edge i),v.inner⟩

def number : Code X K → Code Y H :=
  Sum.map (Option.map e) (ren e f)

lemma ren_hit (σ : K → Ordering) (i j : X) (k : Option K) :
    hit (σ ∘ f.symm) (e i) (Option.map f k) (e j) = hit σ i k j := by
  cases k <;> simp [hit,compareBase]

lemma ren_cross (σ : K → Ordering) (b : Option X) (d : Edge X K) :
    cross (σ ∘ f.symm) (Option.map e b) (renEdge e f d) = cross σ b d := by
  cases d <;> cases b <;> simp [renEdge,cross,ren_hit]

lemma ren_one (σ : K → Ordering) (b : Option X) (p q : Vertex X K) :
    one (σ ∘ f.symm) (Option.map e b) (ren e f p) (ren e f q) = one σ b p q := by
  simp [one,ren,ren_cross,apart,axial]

lemma ren_two (a b : Option X) : two (Option.map e a) (Option.map e b) = two a b := by
  cases a <;> cases b <;> simp [two,compareBase]

lemma ren_pair (p q r : Vertex X K) : paired (ren e f p) (ren e f q) (ren e f r) = paired p q r := by
  simp only [paired,ren,apart,axial]
  cases p.edge q.side <;> rfl

lemma ren_off (p q r : Vertex X K) : off (ren e f p) (ren e f q) (ren e f r) = off p q r := by
  simp only [off,ren_pair]
  rfl

lemma ren_lookup (σ : K → Ordering) (i j k : Code X K) :
    lookup (σ ∘ f.symm) (number e f i) (number e f j) (number e f k) = lookup σ i j k := by
  cases i <;> cases j <;> cases k <;>
    simp only [lookup,number,Sum.map_inl,Sum.map_inr,ren_one,ren_two,ren_off]

end Mnev.Table
