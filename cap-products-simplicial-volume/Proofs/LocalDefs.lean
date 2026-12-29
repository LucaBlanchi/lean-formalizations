module

public import Proofs.Definitions

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

/-- A rank-t local system in vertex frames. Transports in a simplex are
functorial in endpoints and natural under every simplicial operator. Only
indices 0 through the dimension are used in chain operations. -/
structure Transport (X : SSet.{u}) (R : Type v) [CommRing R] (t : ℕ) where
  go : ∀ {n}, X _⦋n⦌ → ℕ → ℕ → (Fin t → R) →ₗ[R] (Fin t → R)
  ident : ∀ {n} (x : X _⦋n⦌) i a, go x i i a = a
  trans : ∀ {n} (x : X _⦋n⦌) i j k a, go x j k (go x i j a) = go x i k a
  natural : ∀ {m n} (x : X _⦋n⦌) (f : ⦋m⦌ ⟶ ⦋n⦌) (i j : Fin (m+1)),
    go (X.map f.op x) i.val j.val = go x (f.toOrderHom i).val (f.toOrderHom j).val

namespace Transport
variable (S : Transport X R t)

/-- Vertex carrying the coefficient of face i. -/
def start (i : ℕ) := if i = 0 then 1 else 0

def diff (d : ℕ) : (X _⦋d⦌ → Fin t → R) →ₗ[R] (X _⦋d+1⦌ → Fin t → R) where
  toFun := fun a x => ∑ i ∈ range (d+2), (-1:R)^i • S.go x (start i) 0 (a (face i x))
  map_add' := by intros; funext x; simp [map_add, smul_add, sum_add_distrib]
  map_smul' := by
    intro r a
    funext x
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sum, smul_comm _ r]

abbrev LocalChains (X : SSet.{u}) (R : Type v) (t q : ℕ) [CommRing R] :=
  X _⦋q⦌ →₀ (Fin t → R)

def edge (x : X _⦋q+1⦌) : (Fin t → R) →ₗ[R] LocalChains X R t q :=
  ∑ i ∈ range (q+2), (-1:R)^i • ((Finsupp.lsingle (face i x)).comp (S.go x 0 (start i)))

def localSub (R : Type v) [CommRing R] (t : ℕ) (A : X.Subcomplex) (q : ℕ) :
    Submodule R (LocalChains X R t q) :=
  Submodule.span R {c | ∃ x ∈ A.obj _, ∃ v, c = Finsupp.single x v}

def rel (A : X.Subcomplex) (q : ℕ) : Submodule R (LocalChains X R t q) :=
  localSub R t A q ⊔ LinearMap.range (Finsupp.lsum R (S.edge (q := q)))

abbrev Target (A : X.Subcomplex) (q : ℕ) := LocalChains X R t q ⧸ S.rel A q

def cls (A : X.Subcomplex) (x : X _⦋q⦌) : (Fin t → R) →ₗ[R] S.Target A q :=
  (S.rel A q).mkQ.comp (Finsupp.lsingle x)

def eval (c : Chains R X m) (d : ℕ) : (S.diff d).ker →ₗ[R] (↥c.support → Fin t → R) where
  toFun := fun a j => c j • a.val (front d j.val)
  map_add' := by intros; funext j; simp [smul_add]
  map_smul' := by intro r a; funext j; exact smul_comm (c j) r (a.val (front d j.val))

def read (A : X.Subcomplex) (c : Chains R X m) (q : ℕ) :
    (↥c.support → Fin t → R) →ₗ[R] S.Target A q where
  toFun := fun w => ∑ j : c.support, S.cls A (back q j.val) (S.go j.val 0 (m-q) (w j))
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [smul_sum]

def capL (A : X.Subcomplex) (c : Chains R X m) (d : ℕ) :
    (S.diff d).ker →ₗ[R] S.Target A (m-d) :=
  (S.read A c (m-d)).comp (S.eval c d)

def image (A : X.Subcomplex) (α : homology R A m) (d : ℕ) :=
  (S.capL A (representative A α) d).range

def localCycles (A : X.Subcomplex) : (q : ℕ) → Submodule R (LocalChains X R t q) := fun q => match q with
  | 0 => ⊤
  | q+1 => (localSub R t A q).comap (Finsupp.lsum R (S.edge (q := q)))

def localHomology (A : X.Subcomplex) (q : ℕ) : Submodule R (S.Target A q) :=
  (S.localCycles A q).map (S.rel A q).mkQ

def localExacts : (d : ℕ) → Submodule R (X _⦋d⦌ → Fin t → R) := fun d => match d with
  | 0 => ⊥
  | d+1 => (S.diff d).range

def localCob (d : ℕ) := (S.localExacts d).comap (S.diff d).ker.subtype

abbrev LocalCohomology (d : ℕ) := (S.diff d).ker ⧸ S.localCob d

end Transport

end
end CapVolume
