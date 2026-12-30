module
public import Proofs.Bands.Wire

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}

structure Piece (φ : ∀ i, B →* A i) where
  elt : PushoutI φ
  items : ∀ k, Word ℕ (A k)
  turns : Bool → List ℕ
  ok : Travels φ false false 0 0 false false elt items turns

def cargo (k : Bool) (U : List (Piece φ)) : Word ℕ (A k) := U.flatMap (fun a => a.items k)
def tags (k : Bool) (U : List (Piece φ)) : List ℕ := U.flatMap (fun a => a.turns k)
def sales (q : ∀ i, Dual (A i)) (W : ∀ k, Word ℕ (A k)) :=
  sumOn (fun a => q false (atom a.val)) (W false) + sumOn (fun a => q true (atom a.val)) (W true)

structure Stock (n : ℕ) (U : List (Piece φ)) (W L : ∀ k, Word ℕ (A k)) (m : ℕ) : Prop where
  edges : ∀ k, cargo k U ~ twice (L k) ++ W k
  paired : ∀ k a, a ∈ L k → a.seam = true
  term : ∀ k a, a ∈ W k → a.seam = false ∧ a.src = a.dst
  fresh : ∀ k, Fresh n ((W k).map Arrow.src ++ tags k U)
  count : (L false).length + (L true).length = m + (tags true U).length

def Charges (φ : ∀ i, B →* A i) (q : ∀ i, Dual (A i))
    (w : List (PushoutI φ)) (m : ℕ) (b : ℝ) :=
  ∀ n : ℕ, ∃ (U : List (Piece φ)), ∃ W L, U.map Piece.elt = w ∧ Stock n U W L m ∧ sales q W = b

lemma twice_add (a b : Word I B) : twice (a++b) = twice a ++ twice b := by simp [twice]
lemma twice_perm (a : Word I B) : a ++ a.map Arrow.rev ~ twice a := by
  induction a with
  | nil => exact Perm.refl _
  | cons a w ih =>
    rw [cons_append,map_cons]
    exact (perm_middle.trans (ih.cons _)).cons _

lemma pull_perm {α β : Type*} (f : α → β) {u : List α} {v : List β} (h : u.map f ~ v) :
    ∃ t, t ~ u ∧ t.map f = v := by
  induction v generalizing u with
  | nil =>
    have := h.eq_nil
    simp at this
    exact ⟨[],by rw [this],rfl⟩
  | cons a v ih =>
    obtain ⟨b,hb,rfl⟩ := mem_map.mp (h.mem_iff.mpr mem_cons_self)
    obtain ⟨l,r,rfl⟩ := mem_iff_append.mp hb
    obtain ⟨t,p,e⟩ := ih (((@perm_middle _ b l r).map f).symm.trans h).cons_inv
    exact ⟨b::t,(p.cons _).trans perm_middle.symm,by rw [map_cons,e]⟩

variable {q : ∀ i, Dual (A i)} {w t : List (PushoutI φ)} {m k : ℕ} {a b : ℝ}

lemma Charges.perm (h : Charges φ q w m a) (hp : w ~ t) : Charges φ q t m a := by
  intro n
  obtain ⟨U,W,L,rfl,hU,e⟩ := h n
  obtain ⟨V,hv,rfl⟩ := pull_perm _ hp
  have he (k) : tags k U ~ tags k V := hv.symm.flatMap_right _
  exact ⟨V,W,L,rfl,⟨fun i => (hv.flatMap_right _).trans (hU.edges i),
    hU.paired,hU.term,fun i => (hU.fresh i).perm ((he i).append_left _),
    by rw [← (he true).length_eq,hU.count]⟩,e⟩

lemma fresh_append (n : ℕ) (u v : List ℕ) (h : Fresh n u)
    (k : ℕ) (he : ∀ x ∈ u, x < k) (hn : n ≤ k) (p : Fresh k v) :
    Fresh n (u++v) := by
  refine ⟨h.1.append p.1 (fun {x} hx hv => (he x hx).not_ge (p.2 _ hv)),?_⟩
  intro x hx
  exact (mem_append.mp hx).elim (h.2 _) (fun hv => hn.trans (p.2 _ hv))

lemma Charges.add (h : Charges φ q w m a) (g : Charges φ q t k b) :
    Charges φ q (w++t) (m+k) (a+b) := by
  intro n
  obtain ⟨U,W,L,rfl,hU,rfl⟩ := h n
  let D i := (W i).map Arrow.src ++ tags i U
  let r := n + (D false).sum + (D true).sum + 1
  have hr (i : Bool) (x) (hx : x ∈ D i) : x < r := by
    have := le_sum_of_mem hx
    cases i <;> unfold r <;> omega
  obtain ⟨V,Z,M,rfl,hV,rfl⟩ := g r
  refine ⟨U++V,fun i => W i ++ Z i,fun i => L i ++ M i,map_append,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro i
    rw [twice_add]
    unfold cargo
    rw [flatMap_append]
    exact ((hU.edges i).append (hV.edges i)).trans (perm_four _ _ _ _)
  · intro i e he; exact (mem_append.mp he).elim (hU.paired i e) (hV.paired i e)
  · intro i e he; exact (mem_append.mp he).elim (hU.term i e) (hV.term i e)
  · intro i
    rw [map_append]
    unfold tags; rw [flatMap_append]
    exact (fresh_append n _ _ (hU.fresh i) r (hr i) (by unfold r; omega) (hV.fresh i)).perm (perm_four _ _ _ _)
  · have u := hU.count
    have v := hV.count
    simp only [length_append,tags,flatMap_append] at *
    omega
  unfold sales
  rw [sumOn_append,sumOn_append]
  ring

end DiagonalAmalgam.Bands
