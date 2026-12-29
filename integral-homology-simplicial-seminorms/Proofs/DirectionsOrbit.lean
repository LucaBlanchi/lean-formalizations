module

public import Proofs.Directions
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Image

@[expose] public section

namespace ZeroSeminorm.Diagonal.Amalgam

open scoped Classical
noncomputable section

variable {G : Type} [Group G] {P : Bool → Subgroup G} {x y u v r a b k : G}

def mal (P : Bool → Subgroup G) : Prop :=
  ∀ v, v ∈ P true → v ∉ mid P → {a | a ∈ mid P ∧ v⁻¹*a*v ∈ mid P}.Finite

def orbit (P : Bool → Subgroup G) (v : G) : Set G :=
  {z | ∃ a b, a ∈ mid P ∧ b ∈ mid P ∧ z=a*v*b}

theorem orbit_ne (P : Bool → Subgroup G) (v : G) : (orbit P v).Nonempty :=
  ⟨v,1,1,(mid P).one_mem,(mid P).one_mem,by simp⟩

theorem sub_orbit (ha : a ∈ mid P) (hb : b ∈ mid P) : orbit P (a*v*b) ⊆ orbit P v := by
  rintro _ ⟨m,n,hm,hn,rfl⟩
  exact ⟨m*a,b*n,(mid P).mul_mem hm ha,(mid P).mul_mem hb hn,by group⟩

def rep (P : Bool → Subgroup G) (v : G) : G := Classical.choose (orbit_ne P v)

theorem rep_eq (ha : a ∈ mid P) (hb : b ∈ mid P) :
    rep P (a*v*b) = rep P v := by
  have he : orbit P (a*v*b) = orbit P v := by
    refine Set.Subset.antisymm (sub_orbit ha hb) ?_
    have h := sub_orbit (v:=a*v*b) ((mid P).inv_mem ha) ((mid P).inv_mem hb)
    rwa [show a⁻¹*(a*v*b)*b⁻¹ = v by group] at h
  unfold rep
  apply congrArg (fun s : {s : Set G // s.Nonempty} => Classical.choose s.2)
    (show (⟨orbit P (a*v*b),orbit_ne P _⟩ : {s : Set G // s.Nonempty}) = ⟨_,orbit_ne P v⟩ from
    Subtype.ext he)

def orbitSel (P : Bool → Subgroup G) (v : G) : Set G :=
  {a | a ∈ mid P ∧ ∃ b, b ∈ mid P ∧ v=a*rep P v*b}

theorem orbitSel_ne (P : Bool → Subgroup G) (v : G) : (orbitSel P v).Nonempty := by
  obtain ⟨a,b,ha,hb,h⟩ : rep P v ∈ orbit P v := Classical.choose_spec (orbit_ne P v)
  exact ⟨a⁻¹,(mid P).inv_mem ha,b⁻¹,(mid P).inv_mem hb,by rw [h]; group⟩

theorem orbitSel_finite (h : mal P) (hv : v ∈ P true) (hn : v ∉ mid P) :
    (orbitSel P v).Finite := by
  obtain ⟨a,ha,b,hb,he⟩ := orbitSel_ne P v
  apply ((h _ hv hn).image (fun m => m*a)).subset
  rintro k ⟨hk,c,hc,hf⟩
  refine ⟨k*a⁻¹,⟨(mid P).mul_mem hk ((mid P).inv_mem ha),?_⟩,by simp⟩
  have hg : v⁻¹*(k*a⁻¹)*v = c⁻¹*b := by
    calc
      _ = (k*rep P v*c)⁻¹*(k*a⁻¹)*(a*rep P v*b) := by
        exact congrArg₂ (fun x y => x⁻¹*(k*a⁻¹)*y) hf he
      _ = _ := by group
  rw [hg]
  exact (mid P).mul_mem ((mid P).inv_mem hc) hb

theorem orbitSel_mul (ha : a ∈ mid P) (hb : b ∈ mid P) (hk : k ∈ orbitSel P v) :
    a*k ∈ orbitSel P (a*v*b) := by
  obtain ⟨hk,c,hc,h⟩ := hk
  refine ⟨(mid P).mul_mem ha hk,c*b,(mid P).mul_mem hc hb,?_⟩
  rw [rep_eq ha hb]
  calc
    _ = a*(k*rep P v*c)*b := congrArg (fun z => a*z*b) h
    _ = _ := by group

def sel (P : Bool → Subgroup G) (x : G) : Set G :=
  {k | (x ∈ P false ∧ k=x) ∨ ∃ u v r m, Far P x u v r ∧ m ∈ orbitSel P v ∧ k=u*m}

theorem sel_center (hx : x ∈ P false) (hp : FreePair P) : sel P x = {x} := by
  ext k
  constructor
  · rintro (⟨_,rfl⟩|⟨_,_,_,_,hf,_⟩)
    · rfl
    · exact (hf.outside hp hx).elim
  · exact fun h => .inl ⟨hx,h⟩

theorem Far.sel_eq (hx : Far P x u v r) (hp : FreePair P) :
    sel P x = (fun m => u*m) '' orbitSel P v := by
  ext k
  constructor
  · rintro (⟨h,_⟩|⟨a,b,s,m,hy,hm,rfl⟩)
    · exact (hx.outside hp h).elim
    have hh := hx.unique hy hp
    have h := orbitSel_mul hh.1 ((mid P).inv_mem hh.2) hm
    rw [show (u⁻¹*a)*b*(v⁻¹*(u⁻¹*a)*b)⁻¹ = v by group] at h
    exact ⟨_,h,by group⟩
  · rintro ⟨m,hm,rfl⟩
    exact .inr ⟨u,v,r,m,hx,hm,rfl⟩

theorem sel_sub (hk : k ∈ sel P x) : k ∈ P false := by
  rcases hk with ⟨hx,rfl⟩|⟨_,_,_,_,h,hm,rfl⟩
  · exact hx
  · exact (P false).mul_mem h.center hm.1.1

theorem sel_left (ha : a ∈ P false) (hk : k ∈ sel P x) : a*k ∈ sel P (a*x) := by
  rcases hk with ⟨hx,rfl⟩|⟨u,v,r,m,h,hm,rfl⟩
  · exact .inl ⟨(P false).mul_mem ha hx,rfl⟩
  · exact .inr ⟨a*u,v,r,m,⟨(P false).mul_mem ha h.center,h.leaf,h.remote,h.tail,
        by rw [h.factor]; group⟩,hm,(mul_assoc _ _ _).symm⟩

theorem sel_ne (hp : FreePair P) (x : G) : (sel P x).Nonempty := by
  by_cases hx : x ∈ P false
  · rw [sel_center hx hp]
    exact Set.singleton_nonempty _
  obtain ⟨_,_,_,h⟩ := hp.far hx
  rw [h.sel_eq hp]
  exact (orbitSel_ne _ _).image _

theorem sel_fin (hp : FreePair P) (hm : mal P) (x : G) : (sel P x).Finite := by
  by_cases hx : x ∈ P false
  · rw [sel_center hx hp]
    exact Set.finite_singleton _
  obtain ⟨_,_,_,h⟩ := hp.far hx
  rw [h.sel_eq hp]
  exact (orbitSel_finite hm h.leaf h.remote).image _

end
end ZeroSeminorm.Diagonal.Amalgam
