module

public import Proofs.FanoDual

/-! A parity projection would use distinct variables at all selector
addresses and at the three points of every attainable line. Hence every
line would be attainable, forcing all seven point labels to be distinct. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Fano
open Finset
open scoped Classical
variable {k : ℕ} {B : Type} [Fintype B] {s : Cube (Fin 3) → Fin 7}

def active (p : Bits k → Option B) (l : Fin 7) : Option (Select k ⊕ Fin 3) → Option B
  | none => none
  | some (.inl i) => p (.inl i)
  | some (.inr j) => p (.inr (line l j))

def pull (p : Bits k → Option B) (b : Bits k → Bool) (x : Cube B) (i : Bits k) :=
  Bool.xor (b i) ((p i).elim false x)

theorem bijection {p : Bits k → Option B} {b : Bits k → Bool}
    (hB : Fintype.card B = 9+k) (h : ∀ x,block k s (pull p b x) = parity B x)
    (x : Cube B) : Function.Bijective (active p (s (select (pull p b x ∘ Sum.inl)))) := by
  let l := s (select (pull p b x ∘ Sum.inl))
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by simp [Select,hB];omega⟩
  rintro (_|i)
  · exact ⟨none,rfl⟩
  by_contra! hmiss
  have fix (j : Bits k) (hj : p j ≠ some i) : pull p b (flip i x) j = pull p b x j := by
    unfold pull
    cases e : p j with
    | none => rfl
    | some t =>
      have ht : t ≠ i := fun he => hj (by rw [e,he])
      simp [flip,ht]
  have e : pull p b (flip i x) ∘ Sum.inl = pull p b x ∘ Sum.inl := by
    funext j
    exact fix (.inl j) (hmiss (some (.inl j)))
  have a : pull p b (flip i x) ∘ Sum.inr ∘ line l = pull p b x ∘ Sum.inr ∘ line l := by
    funext j
    exact fix (.inr (line l j)) (hmiss (some (.inr j)))
  have u : parity B (flip i x) = parity B x := by
    rw [← h,← h,block,block,e]
    unfold l at a
    rw [a]
  have v := parity_flip i x
  rw [u] at v
  cases hp : parity B x <;>norm_num [hp] at v

omit [Fintype B] in
theorem realize {p : Bits k → Option B} {l : Fin 7} (hp : Function.Bijective (active p l))
    (b : Bits k → Bool) (y : Cube (Fin 3)) :
    ∃ x : Cube B,select (pull p b x ∘ Sum.inl) = y := by
  let v : Cube (Select k) := Sum.elim (fun i => if i.2 then y i.1 else false) (fun _ => false)
  let e := Equiv.ofBijective _ hp
  let a : Option (Select k ⊕ Fin 3) → Bool
    | some (.inl i) => Bool.xor (b (.inl i)) (v i)
    | _ => false
  let x : Cube B := fun i => a (e.symm (some i))
  refine ⟨x,?_⟩
  have eq : pull p b x ∘ Sum.inl = v := by
    funext i
    have ne : p (.inl i) ≠ none := fun h =>
      (by simp : (some (.inl i) : Option (Select k ⊕ Fin 3)) ≠ none) (hp.1 h)
    have z := e.symm_apply_apply (some (.inl i))
    change e.symm (p (.inl i)) = _ at z
    cases h : p (.inl i) with
    | none => contradiction
    | some t =>
      rw [h] at z
      simp [pull,h,x,z,a]
  rw [eq]
  funext i
  simp [select,v]

theorem obstruction (k : ℕ) (hs : Function.Surjective s) :
    ¬projects (block k s) (parity (Fin (9+k))) := by
  rintro ⟨p,b,h⟩
  have e := bijection (p:=p) (b:=b) (s:=s) (Fintype.card_fin _) h
  have all (l : Fin 7) : Function.Injective (active p l) := by
    obtain ⟨y,hy⟩ := hs l
    obtain ⟨x,hx⟩ := realize (e (fun _ => false)) b y
    rw [← hy,← hx]
    exact (e x).1
  have inj : Function.Injective p := by
    rintro (i|i) (j|j) he
    · have a := all 0 (a₁:=some (.inl i)) (a₂:=some (.inl j)) he
      simp at a
      rw [a]
    · obtain ⟨l,a,_,rfl,_⟩ := through j j
      have ha := all l (a₁:=some (.inl i)) (a₂:=some (.inr a)) he
      simp at ha
    · obtain ⟨l,a,_,rfl,_⟩ := through i i
      have ha := all l (a₁:=some (.inr a)) (a₂:=some (.inl j)) he
      simp at ha
    obtain ⟨l,a,c,rfl,rfl⟩ := through i j
    have ha := all l (a₁:=some (.inr a)) (a₂:=some (.inr c)) he
    simp at ha
    rw [ha]
  have hcard := Fintype.card_le_of_injective p inj
  simp [Bits,Select] at hcard
  omega

end ParityComposition.Fano
