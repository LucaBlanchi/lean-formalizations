module
public import Mathlib.Algebra.Group.Subgroup.Map
public import Proofs.Pops
public import Proofs.Sample

@[expose] public section
noncomputable section
namespace Cheeger
open Finset
variable {G : Type} [Group G]

structure Code where
  allow : ℤ → Prop
  sym : ∀ i, allow i → allow (-i)
  ir : ¬allow 0

namespace Code
open Stacks
variable (D : Code)

abbrev Label := ℤ × Bool

def edge (x y : Label) := D.allow (y.1-x.1)

theorem swap (x y : Label) (h : D.edge x y) : D.edge y x := by
  simpa [edge] using D.sym _ h

structure State where
  z : ℤ
  count : ℤ → ℤ
  stack : Store Label

def initial : State := ⟨0,0,zeroStore _⟩

def advance : Equiv.Perm State where
  toFun s := {s with z := s.z+1}
  invFun s := {s with z := s.z-1}
  left_inv s := by simp
  right_inv s := by simp

def act (z : ℤ) := toggle D.edge (z,true) * toggle D.edge (z,false)

def lamp : Equiv.Perm State where
  toFun s := ⟨s.z, s.count + Pi.single s.z 1,D.act s.z s.stack⟩
  invFun s := ⟨s.z, s.count - Pi.single s.z 1,(D.act s.z)⁻¹ s.stack⟩
  left_inv s := by simp
  right_inv s := by simp

def group : Subgroup (Equiv.Perm State) := Subgroup.closure {advance,D.lamp}
def time : D.group := ⟨advance,Subgroup.subset_closure (by simp)⟩
def light : D.group := ⟨D.lamp,Subgroup.subset_closure (by simp)⟩

def atZero (g : D.group) : State := g.val initial

@[simp] theorem state_time (g : D.group) :
    D.atZero (D.time*g) = {D.atZero g with z := (D.atZero g).z + 1} := rfl

@[simp] theorem state_light (g : D.group) :
    D.atZero (D.light*g) = ⟨(D.atZero g).z,(D.atZero g).count + Pi.single (D.atZero g).z 1,
      D.act (D.atZero g).z (D.atZero g).stack⟩ := rfl

theorem enabled (g : D.group) : reachable D.edge (D.atZero g).stack := by
  let ok (w : Equiv.Perm State) := ∀ s : State, reachable D.edge s.stack →
    reachable D.edge (w s).stack
  have comp {u v} (h : ok u) (k : ok v) : ok (u*v) := fun s e => h _ (k _ e)
  have bothok : ok g.val ∧ ok g.val⁻¹ := by
    have hg := g.property
    generalize g.val = w at hg ⊢
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact ⟨fun _ h => h,fun _ h => h⟩
      constructor
      · intro s h
        exact after (after h (s.z,false)) (s.z,true)
      · intro s h
        change reachable D.edge (((toggle D.edge (s.z,true) * toggle D.edge (s.z,false))⁻¹) s.stack)
        rw [mul_inv_rev]
        exact after (after h (s.z,true)) (s.z,false)
    | one => exact ⟨fun _ h => h,fun _ h => h⟩
    | mul x y _ _ h k => rw [mul_inv_rev]; exact ⟨comp h.1 k.1,comp k.2 h.2⟩
    | inv x _ h => rw [inv_inv]; exact ⟨h.2,h.1⟩
  exact bothok.1 initial ⟨[],rfl⟩

theorem marked : Marked D.time D.light := by
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_,?_⟩
  · have eq : (1:ℤ) = 0 := congrArg (fun g => (D.atZero g).z) e
    omega
  · have eq := congrArg (fun g => (D.atZero g).count 0) e
    change ((0 : ℤ → ℤ) + (Pi.single 0 1 : ℤ → ℤ)) 0 = 0 at eq
    simp at eq
  · have eq : (1:ℤ) = -1 := congrArg (fun g => (D.atZero g).z) e
    omega
  · have eq := congrArg (fun g => (D.atZero g).count 0) e
    change ((0 : ℤ → ℤ) + (Pi.single 0 1 : ℤ → ℤ)) 0 = ((0 : ℤ → ℤ) - (Pi.single 0 1 : ℤ → ℤ)) 0 at eq
    simp at eq
  · have eq : (1:ℤ) = 0 := congrArg (fun g => (D.atZero g).z) e
    omega
  · have eq : (1:ℤ) = 0 := congrArg (fun g => (D.atZero g).z) e
    omega
  · apply top_unique
    let H := Subgroup.closure ({D.time,D.light} : Set D.group)
    intro w _
    have hw : w.val ∈ H.map D.group.subtype := by
      refine (show D.group ≤ H.map D.group.subtype from ?_) w.property
      exact (Subgroup.closure_le (K := H.map D.group.subtype) (k := {advance,D.lamp})).mpr (by
        rintro s (rfl|hs)
        · exact ⟨D.time,Subgroup.subset_closure (by simp),rfl⟩
        change s = D.lamp at hs
        exact ⟨D.light,Subgroup.subset_closure (by simp),hs.symm⟩)
    obtain ⟨u,hu,eq⟩ := hw
    exact (show u = w from Subtype.ext eq) ▸ hu

end Code
end Cheeger
