module

public import Proofs.GluingDiff

@[expose] public section

namespace ZeroSeminorm.Diagonal.Amalgam

open Monoid.PushoutI
open scoped Classical
noncomputable section

def almost {J : Type} [Group J] (A : Subgroup J) :=
  ∀ v, v ∉ A → {a | a ∈ A ∧ v⁻¹*a*v ∈ A}.Finite

variable {E J H : Type} [Group E] [Group J] [Group H]

def Two (E J : Type) : Bool → Type
  | false => E
  | true => J

instance twoGroup (i : Bool) : Group (Two E J i) := by
  cases i
  · exact ‹Group E›
  · exact ‹Group J›

def diagram (u : H →* E) (v : H →* J) : ∀ i,H →* Two E J i
  | false => u
  | true => v

abbrev join (u : H →* E) (v : H →* J) := Monoid.PushoutI (diagram u v)
def enter (u : H →* E) (v : H →* J) : E →* join u v := of (φ:=diagram u v) false
def guest (u : H →* E) (v : H →* J) : J →* join u v := of (φ:=diagram u v) true

variable {u : H →* E} {v : H →* J}

theorem diagram_inj (hu : Function.Injective u) (hv : Function.Injective v) :
    ∀ i, Function.Injective (diagram u v i) := by
  rintro (_|_)
  · exact hu
  · exact hv

theorem leaf_range (hu : Function.Injective u) (hv : Function.Injective v) :
    v.range.map (guest u v) = mid (sides (diagram u v)) := by
  rw [← MonoidHom.range_comp]
  exact (congrArg MonoidHom.range (of_comp_eq_base (φ:=diagram u v) true)).trans
    (inf_of_range_eq_base_range (diagram_inj hu hv) (i:=false) (j:=true) (by decide)).symm

def bond (hu : Function.Injective u) (hv : Function.Injective v) (hm : almost v.range) :
    Bond (enter u v) u.range where
  parts := sides (diagram u v)
  inj := of_injective (diagram_inj hu hv) false
  ran := rfl
  edge := by
    rw [← MonoidHom.range_comp]
    exact (congrArg MonoidHom.range (of_comp_eq_base (φ:=diagram u v) false)).trans
      (inf_of_range_eq_base_range (diagram_inj hu hv) (i:=false) (j:=true) (by decide)).symm
  free := pushout_free (diagram_inj hu hv)
  malnormal := by
    intro x hx hn
    obtain ⟨y,rfl⟩ : x ∈ (guest u v).range := hx
    rw [← leaf_range hu hv] at hn
    have hy : y ∉ v.range := fun h => hn ⟨_,h,rfl⟩
    apply ((hm y hy).image (guest u v)).subset
    rintro a ⟨ha,h⟩
    rw [← leaf_range hu hv] at ha h
    obtain ⟨z,hz,rfl⟩ := ha
    rw [← map_inv,← map_mul,← map_mul] at h
    obtain ⟨q,hq,he⟩ := h
    have inj : Function.Injective (guest u v) := of_injective (diagram_inj hu hv) true
    exact ⟨_,⟨hz,inj he ▸ hq⟩,rfl⟩

end
end ZeroSeminorm.Diagonal.Amalgam
