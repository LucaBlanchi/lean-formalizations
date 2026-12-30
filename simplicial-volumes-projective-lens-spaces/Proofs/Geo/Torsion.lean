module

public import Proofs.Geo.Modulus

/-! Torsion bounds for every three-dimensional fundamental cycle. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

def supportVolume (A X : Type) [CommRing A] [TopologicalSpace X] (n : ℕ) :=
  sInf {t : ℕ | ∃ z : Sc A X (n+1), Basis Set.univ z ∧ z.support.card = t}

def normVolume (D X : Type) [NormedCommRing D] [TopologicalSpace X] (n : ℕ) :=
  sInf {t : ℝ | ∃ z : Sc D X (n+1), Basis Set.univ z ∧ size z = t}

def sv (A : Type) [CommRing A] (r : ℕ) [NeZero r] (k : ℕ) :=
  supportVolume A (Odd r k) (2*k+1)

def nv (D : Type) [NormedCommRing D] (r : ℕ) [NeZero r] (k : ℕ) :=
  normVolume D (Odd r k) (2*k+1)

lemma sv_le {c : Sc A (Odd r k) (2*k+2)} (g : Basis Set.univ c) :
    sv A r k ≤ c.support.card := Nat.sInf_le (show c.support.card ∈
      {t | ∃ z : Sc A (Odd r k) (2*k+2), Basis Set.univ z ∧ z.support.card = t} from ⟨_,g,rfl⟩)

lemma sv_min (A : Type) [CommRing A] (r : ℕ) [NeZero r] (k : ℕ) :
    ∃ c : Sc A (Odd r k) (2*k+2), Basis Set.univ c ∧ c.support.card = sv A r k := by
  let S := {t | ∃ z : Sc A (Odd r k) (2*k+2), Basis Set.univ z ∧ z.support.card = t}
  have t : S.Nonempty := ⟨_,_,odd_basis r k,rfl⟩
  exact Nat.sInf_mem t

lemma nv_le {D : Type} [NormedCommRing D] {c : Sc D (Odd r k) (2*k+2)} (g : Basis Set.univ c) :
    nv D r k ≤ size c := by
  unfold nv normVolume
  refine csInf_le ?_ ⟨_,g,rfl⟩
  exact ⟨0,fun _ ⟨x,_,e⟩ => e ▸ sum_nonneg fun _ _ => norm_nonneg _⟩

lemma le_nv {D : Type} [NormedCommRing D] {t : ℝ}
    (h : ∀ c : Sc D (Odd r k) (2*k+2), Basis Set.univ c → t ≤ size c) : t ≤ nv D r k := by
  unfold nv normVolume
  exact le_csInf ⟨_,_,odd_basis r k,rfl⟩ (fun _ ⟨c,g,e⟩ => e ▸ h c g)

omit [NeZero r] in lemma tet_word (w : Word (ZMod r)) (q : w.length = 3) : ∃ t : Tet r, listTet t = w := by
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,w⟩⟩⟩⟩ <;> simp at q
  exact ⟨(a,b,c),rfl⟩

lemma torsion_sv {q : ℕ} (d : q ∣ r) (φ : A →+* ZMod q) (l : Local A p) (e : p ∣ r) :
    q ≤ 2^(sv A r 1 + 1) := by
  obtain ⟨c,g,m⟩ := sv_min A r 1
  let v : c.support → A := fun i => c i.val
  choose t ht using fun i : c.support => tet_word (read i.val) (read_length _)
  have f (u : Word (ZMod r) → A) :
      dataValue univ v (listTet ∘ t) u = dataValue c.support c read u := by
    simp only [dataValue,v,Function.comp_apply,ht]
    exact Finset.sum_coe_sort c.support (fun x => c x * u (read x))
  have b := Presented.of_basis l e g
  have h : Presented univ v (listTet ∘ t) 1 :=
    ⟨fun i _ => by rw [Function.comp_apply,ht];exact read_length _,
      fun u => (f _).trans (b.closed u),by rw [f];exact b.detects⟩
  have j : Fintype.card c.support = sv A r 1 := (Fintype.card_coe _).trans m
  rw [←j]
  exact tetra_bound d φ h l e (fun _ b => j ▸ sv_le b)
    (fun i => Finsupp.mem_support_iff.mp i.property)

end CyclicBar.Geo
