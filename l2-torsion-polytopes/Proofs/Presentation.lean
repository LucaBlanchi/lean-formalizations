module

public import Proofs.Relator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Option

@[expose] public noncomputable section

namespace FoxPolytopes

open Classical

abbrev Gen (ι : Type) := Bool ⊕ ι

def relation (ι : Type) : FreeGroup (Gen ι) :=
  FreeGroup.of (.inl false) ^ 2 * (FreeGroup.of (.inl true) ^ 3)⁻¹
def loop {ι : Type} (i : ι) : FreeGroup (Gen ι) :=
  let x := FreeGroup.of (.inr i : Gen ι)
  let z := FreeGroup.of (.inl false : Gen ι) ^ 2
  x * z * (z * x)⁻¹

def relations (ι : Type) := insert (relation ι) (Set.range (@loop ι))
abbrev Model (ι : Type) := PresentedGroup (relations ι)
abbrev Lattice (ι : Type) := Option ι → Cyclic

variable {ι : Type}
def a (ι : Type) : Model ι := PresentedGroup.of (.inl false)
def b (ι : Type) : Model ι := PresentedGroup.of (.inl true)
def x (i : ι) : Model ι := PresentedGroup.of (.inr i)

lemma model_rel (ι : Type) : a ι ^ 2 = b ι ^ 3 := by
  have hh := PresentedGroup.one_of_mem (rels:=relations ι) (x:=relation ι) (Set.mem_insert _ _)
  rw [relation,map_mul,map_inv,map_pow,map_pow,mul_inv_eq_one] at hh
  exact hh

def extendModel {D : Type} [Group D] (u v : D) (f : ι → D) (hr : u^2 = v^3)
    (hx : ∀ i, f i * u^2 = u^2 * f i) : Model ι →* D :=
  PresentedGroup.toGroup (f:=Sum.elim (fun t : Bool => if t then v else u) f) (by
    intro w hw
    rcases hw with e|⟨i,rfl⟩
    · change w = relation ι at e
      rw [e]; simp [relation,hr]
    · simp [loop,hx])

@[simp] lemma model_a {D : Type} [Group D] {u v : D} {f : ι → D} {hr hx} :
    extendModel u v f hr hx (a ι) = u := by rw [extendModel,a,PresentedGroup.toGroup.of]; rfl

@[simp] lemma model_b {D : Type} [Group D] {u v : D} {f : ι → D} {hr hx} :
    extendModel u v f hr hx (b ι) = v := by rw [extendModel,b,PresentedGroup.toGroup.of]; rfl

@[simp] lemma model_x {D : Type} [Group D] {u v : D} {f : ι → D} {hr hx} (i : ι) :
    extendModel u v f hr hx (x i) = f i := by rw [extendModel,x,PresentedGroup.toGroup.of]; rfl

def basis (j : Option ι) : Lattice ι :=
  Pi.mulSingle j (Multiplicative.ofAdd (1:ℤ))

def coord (ι : Type) : Model ι →* Lattice ι :=
  extendModel (basis none ^ 3) (basis none ^ 2) (fun i => basis (some i))
    (by rw [← pow_mul,← pow_mul]) (fun _ => mul_comm _ _)

def representative : Option ι → Model ι
  | none => a ι * (b ι)⁻¹
  | some i => x i

lemma coord_rep (j : Option ι) : coord ι (representative j) = basis j := by
  cases j <;> simp [representative,coord,pow_succ,mul_assoc]

variable [Fintype ι]

def linear {D : Type} [CommGroup D] (e : Option ι → D) : Lattice ι →* D where
  toFun := fun v => ∏ i, e i ^ (v i).toAdd
  map_one' := by simp
  map_mul' := by intro u v; simp [zpow_add,Finset.prod_mul_distrib]

lemma linear_basis {D : Type} [CommGroup D] (e : Option ι → D) (j : Option ι) :
    linear e (basis j) = e j := by
  change (∏ i, e i ^ (basis j i).toAdd) = _
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [basis]
  · intro i _ h; simp [basis,h]

lemma linear_self (v : Lattice ι) : linear basis v = v := by
  funext j
  change (∏ i, (basis i) ^ (v i).toAdd) j = _
  rw [Finset.prod_apply,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · apply Multiplicative.toAdd.injective; simp [basis]
  · intro i _ h; simp [basis,Ne.symm h]

lemma coord_surj (ι : Type) [Fintype ι] : Function.Surjective (coord ι) := by
  intro v
  change v ∈ (coord ι).range
  rw [← linear_self v]
  change (∏ i, (basis i) ^ (v i).toAdd) ∈ (coord ι).range
  generalize (Finset.univ : Finset (Option ι)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (coord ι).range.mul_mem ((coord ι).range.zpow_mem
      (show basis i ∈ (coord ι).range from ⟨_,coord_rep i⟩) _) ih

lemma commutative_rel {D : Type} [CommGroup D] {u v : D} (he : u^2 = v^3) :
    (u*v⁻¹)^3 = u ∧ (u*v⁻¹)^2 = v := by
  constructor
  · rw [mul_pow,inv_pow,← he]; change u^(2+1) * (u^2)⁻¹ = u
    rw [pow_succ',mul_assoc,mul_inv_cancel,mul_one]
  · rw [mul_pow,inv_pow,he]; change v^(2+1) * (v^2)⁻¹ = v
    rw [pow_succ',mul_assoc,mul_inv_cancel,mul_one]

lemma coord_abelian (ι : Type) [Fintype ι] : AbelianMap (coord ι) := by
  refine ⟨coord_surj ι,?_⟩
  intro D _ f
  let e (i : Option ι) := f (representative i)
  have he : f (a ι) ^ 2 = f (b ι) ^ 3 := by rw [← map_pow,model_rel,map_pow]
  refine ⟨linear e,PresentedGroup.ext ?_⟩
  rintro (t|i)
  · cases t
    · change linear e (coord ι (a ι)) = f (a ι)
      simpa [coord,linear_basis,e,representative] using (commutative_rel he).1
    · change linear e (coord ι (b ι)) = f (b ι)
      simpa [coord,linear_basis,e,representative] using (commutative_rel he).2
  · change linear e (coord ι (x i)) = f (x i)
    simp [coord,linear_basis,e,representative]

end FoxPolytopes
