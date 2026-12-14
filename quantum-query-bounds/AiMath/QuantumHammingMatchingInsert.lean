module

public import AiMath.QuantumHammingMatching

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators

 theorem edge_not_mem_of_disjoint {n : ℕ} (M : Matching n) (e : Edge n)
    (he : Disjoint (endpoints e) (support M)) : e∉M.val := by
  intro hmem
  have hi : e.val.1∈endpoints e := by simp [endpoints]
  exact Finset.disjoint_left.mp he hi (endpoints_subset_support M e hmem hi)

/-- Insert one genuine edge disjoint from all existing endpoints. -/
def insertEdge {n : ℕ} (M : Matching n) (e : Edge n)
    (he : Disjoint (endpoints e) (support M)) : Matching n :=
  ⟨insert e M.val,by
    rw [Finset.coe_insert]
    apply M.property.insert
    intro f hf _
    have hd :=he.mono_right (endpoints_subset_support M f hf)
    exact hd⟩

@[simp] theorem insertEdge_val {n : ℕ} (M : Matching n) (e : Edge n)
    (he : Disjoint (endpoints e) (support M)) :
    (insertEdge M e he).val=insert e M.val :=rfl

 theorem insertEdge_card {n : ℕ} (M : Matching n) (e : Edge n)
    (he : Disjoint (endpoints e) (support M)) :
    (insertEdge M e he).val.card=M.val.card+1 := by
  exact Finset.card_insert_of_notMem (edge_not_mem_of_disjoint M e he)

 theorem support_insertEdge {n : ℕ} (M : Matching n) (e : Edge n)
    (he : Disjoint (endpoints e) (support M)) :
    support (insertEdge M e he)=endpoints e∪support M := by
  simp [support]

 theorem weight_insertEdge {n : ℕ} (z : Fin n→ℝ) (M : Matching n) (e : Edge n)
    (he : Disjoint (endpoints e) (support M)) :
    weight z (insertEdge M e he)=(z e.val.1-z e.val.2)*weight z M := by
  exact Finset.prod_insert (edge_not_mem_of_disjoint M e he)

/-- Erasure keeps the remaining edges pairwise disjoint. -/
def eraseEdge {n : ℕ} (M : Matching n) (e : Edge n) : Matching n :=
  ⟨M.val.erase e,by
    intro f hf g hg hfg
    exact M.property (Finset.mem_of_mem_erase hf) (Finset.mem_of_mem_erase hg) hfg⟩

@[simp] theorem eraseEdge_val {n : ℕ} (M : Matching n) (e : Edge n) :
    (eraseEdge M e).val=M.val.erase e :=rfl

 theorem erased_edge_disjoint {n : ℕ} (M : Matching n) (e : Edge n) (he : e∈M.val) :
    Disjoint (endpoints e) (support (eraseEdge M e)) := by
  rw [Finset.disjoint_left]
  intro i hie hiM
  rcases (mem_support (eraseEdge M e) i).mp hiM with ⟨f,hf,hif⟩
  have hfM : f∈M.val:=Finset.mem_of_mem_erase hf
  have hfe : f≠e:=(Finset.mem_erase.mp hf).1
  exact Finset.disjoint_left.mp (M.property he hfM hfe.symm) hie hif

@[simp] theorem erase_insertEdge {n : ℕ} (M : Matching n) (e : Edge n)
    (he : Disjoint (endpoints e) (support M)) :
    eraseEdge (insertEdge M e he) e=M := by
  apply Subtype.ext
  exact Finset.erase_insert (edge_not_mem_of_disjoint M e he)

@[simp] theorem insert_eraseEdge {n : ℕ} (M : Matching n) (e : Edge n) (he : e∈M.val) :
    insertEdge (eraseEdge M e) e (erased_edge_disjoint M e he)=M := by
  apply Subtype.ext
  exact Finset.insert_erase he

abbrev Extension (n j : ℕ) :=
  {p : Layer n j×Edge n // Disjoint (endpoints p.2) (support p.1.val)}

abbrev Deletion (n j : ℕ) :=
  {p : Layer n (j+1)×Edge n // p.2∈p.1.val.val}

/-- The actual insertion/deletion bijection underlying the weighted count. -/
def extensionDeletionEquiv (n j : ℕ) : Extension n j≃Deletion n j where
  toFun p :=⟨(⟨insertEdge p.val.1.val p.val.2 p.property,by
    rw [insertEdge_card,p.val.1.property]⟩,p.val.2),Finset.mem_insert_self _ _⟩
  invFun p :=⟨(⟨eraseEdge p.val.1.val p.val.2,by
    change (p.val.1.val.val.erase p.val.2).card=j
    rw [Finset.card_erase_of_mem p.property,p.val.1.property]
    omega⟩,p.val.2),erased_edge_disjoint p.val.1.val p.val.2 p.property⟩
  left_inv p :=by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact erase_insertEdge p.val.1.val p.val.2 p.property
    · rfl
  right_inv p :=by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact insert_eraseEdge p.val.1.val p.val.2 p.property
    · rfl

end AiMath.Quantum.Hamming
