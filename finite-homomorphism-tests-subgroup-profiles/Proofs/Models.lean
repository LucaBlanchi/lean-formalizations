module

public import Proofs.Layers

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Layers

variable {p n : ℕ}

def embed (p : ℕ) : ZMod p →+ ZMod (p^2) :=
  ZMod.lift p ⟨{
    toFun := fun z : ℤ => (p : ZMod (p^2)) * z
    map_zero' := by simp
    map_add' := by intros; simp only [Int.cast_add,mul_add] }, by
      change (p : ZMod (p^2)) * (↑(p : ℤ)) = 0
      rw [Int.cast_natCast,← pow_two,← Nat.cast_pow,ZMod.natCast_self]⟩

def red (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) _

lemma embed_nat (p k : ℕ) : embed p k = (p : ZMod (p^2)) * k := by
  rw [← Int.cast_natCast,embed,ZMod.lift_coe]
  change (p : ZMod (p^2)) * (↑(k : ℤ)) = _
  rw [Int.cast_natCast]

variable [Fact p.Prime]

lemma inject : Function.Injective (embed p) := by
  have e (x : ZMod p) (h : embed p x = 0) : x = 0 := by
    rw [← ZMod.natCast_zmod_val x,embed_nat,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,
      pow_two] at h
    rw [← ZMod.natCast_zmod_val x,ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mul_dvd_mul_left (Fact.out (p := Nat.Prime p)).pos h
  exact fun x y h => sub_eq_zero.mp (e (x-y) (by rw [map_sub,h,sub_self]))

lemma red_exact (x : ZMod (p^2)) :
    red p x = 0 ↔ ∃ z, embed p z = x := by
  constructor
  · intro h
    rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff] at h
    obtain ⟨y,hy⟩ := h
    exact ⟨(y : ZMod p),by rw [embed_nat,← Nat.cast_mul,← hy,ZMod.natCast_zmod_val]⟩
  rintro ⟨z,rfl⟩
  rw [← ZMod.natCast_zmod_val z,embed_nat,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

lemma embed_red (x : ZMod (p^2)) : embed p (red p x) = p • x := by
  rw [← ZMod.natCast_zmod_val x,map_natCast,embed_nat,nsmul_eq_mul]

def square (p n : ℕ) [Fact p.Prime] : Layers p n where
  M := Fin (n+1) → ZMod (p^2)
  top := {
    toFun x i := red p (x i)
    map_zero' := funext fun _ => map_zero _
    map_add' _ _ := funext fun _ => map_add _ _ _ }
  soc := {
    toFun x i := embed p (x i)
    map_zero' := funext fun _ => map_zero _
    map_add' _ _ := funext fun _ => map_add _ _ _ }
  onto x := ⟨fun i => (x i).val,funext fun i =>
    (map_natCast (red p) _).trans (ZMod.natCast_zmod_val _)⟩
  inj := fun _ _ he => funext fun i => inject (congrFun he i)
  exactness x := by
    constructor
    · intro h
      choose z hz using fun i => (red_exact (x i)).mp (congrFun h i)
      exact ⟨z,funext hz⟩
    rintro ⟨z,rfl⟩
    exact funext fun i => (red_exact _).mpr ⟨z i,rfl⟩

def plane (p n : ℕ) [Fact p.Prime] : Layers p n where
  M := Vec p n × Vec p n
  top := AddMonoidHom.fst _ _
  soc := AddMonoidHom.inr _ _
  onto x := ⟨(x,0),rfl⟩
  inj := fun _ _ h => congrArg Prod.snd h
  exactness x :=
    ⟨fun h => ⟨x.2,Prod.ext h.symm rfl⟩,by rintro ⟨z,rfl⟩; rfl⟩

variable {P : Type} [Group P]

lemma square_killed (a b : Character P p) :
    ((square p n).act a b).Killed (p^2) := by
  intro x
  let y : Fin (n+1) → ZMod (p^2) := x
  change p^2 • y = 0
  funext i
  change (p^2 : ℕ) • y i = 0
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

lemma plane_killed (a b : Character P p) : ((plane p n).act a b).Killed p := by
  intro x
  let y : Vec p n × Vec p n := x
  change p • y = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]

lemma square_indec (b : Character P p) {x : P} (hx : b.val x = 1) :
    ((square p n).act (Character.zero P p) b).Indec :=
  (square p n).indec _ _ (Or.inr fun y => funext fun i => (embed_red (y i)).symm) ⟨x,rfl,hx⟩

end TwoProfiles.Tests.Layers
