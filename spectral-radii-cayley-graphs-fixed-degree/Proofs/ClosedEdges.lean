module
public import Proofs.RFBase
public import Mathlib.Data.Nat.Log
@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

open Code

def levels (n : ℕ) : Levels where
  N := n+24
  q k := (3^(Nat.log 3 (k/8+3))) / 2
  pos k := by
    have e : 1 ≤ Nat.log 3 (k/8+3) := Nat.le_log_of_pow_le (by decide) (by simp)
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) e
    norm_num at h
    omega
  bound k := by
    have h := Nat.pow_log_le_self 3 (by omega : k/8+3 ≠ 0)
    omega

theorem late (n r : ℕ) :
    ∀ᶠ i in atTop, 3^r ∣ 2 * (levels n).q (Blocks.row (levels n).width i) + 1 := by
  let L := levels n
  filter_upwards [eventually_ge_atTop (Blocks.start L.width (8*3^r))] with i hi
  let k := Blocks.row L.width i
  have hh : 8*3^r < k+1 := (Blocks.strict L.width).lt_iff_lt.mp (hi.trans_lt (Blocks.bounds _ i).2)
  have he : r ≤ Nat.log 3 (k/8+3) := Nat.le_log_of_pow_le (by decide) (by omega)
  change 3^r ∣ 2*(3^Nat.log 3 (k/8+3) / 2)+1
  have odd : Odd (3^Nat.log 3 (k/8+3)) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
  obtain ⟨a,ha⟩ := odd
  convert pow_dvd_pow 3 he using 1
  omega

def dihedral (m : ℕ) (i : Color) : Equiv.Perm (ZMod m) :=
  if i = 0 then Involutive.toPerm (fun x => 1-x) (fun _ => sub_sub_cancel _ _)
  else if i = 1 then Involutive.toPerm (fun x => -x) neg_neg else 1

theorem dihedral_sq (m : ℕ) (i : Color) : dihedral m i * dihedral m i = 1 := by
  unfold dihedral
  split
  · exact Equiv.ext (fun x => sub_sub_cancel _ _)
  split
  · exact Equiv.ext (fun x => neg_neg _)
  · simp

theorem dw (m q : ℕ) (b : List Bool) :
    ((word q b).map (dihedral m)).prod (0:ZMod m) = q := by
  induction q with
  | zero =>
    have h : ((tailWord b).map (dihedral m)).prod = 1 :=
      List.prod_eq_one (by
        intro a ha
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
        simp [dihedral,(tail_avoids b i hi).1,(tail_avoids b i hi).2])
    simp [word,marker,h]
  | succ q ih =>
    change 1 - -(((word q b).map (dihedral m)).prod (0:ZMod m)) = _
    rw [ih];push_cast;ring

theorem lift_int (w : List Color) : ∃ z : ℤ, ∀ m : ℕ, (w.map (dihedral m)).prod (0:ZMod m) = z := by
  induction w with
  | nil => exact ⟨0,by simp⟩
  | cons i l ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨if i = 0 then 1-z else if i = 1 then -z else z,fun m => ?_⟩
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,hz]
    by_cases h : i = 0
    · simp [dihedral,h,Involutive.toPerm]
    by_cases h' : i = 1 <;> simp [dihedral,h,h',Involutive.toPerm]

theorem detect_late (n : ℕ) (g : Root) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : Root →* H),
      ∀ᶠ i in atTop, f (pos (levels n) i) ≠ f g := by
  obtain ⟨w,rfl⟩ := root_mark.word g
  obtain ⟨z,hz⟩ := lift_int w
  let k := (2*z+1).natAbs
  let m := 3^k
  have mk : k < m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have : NeZero m := ⟨by omega⟩
  obtain ⟨f,hf⟩ := root_lift _ (dihedral_sq m)
  refine ⟨_,inferInstance,inferInstance,f,?_⟩
  filter_upwards [late n k] with i hi
  intro e
  unfold pos at e
  rw [hf,hf] at e
  have eq := congrArg (fun p : Equiv.Perm (ZMod m) => p 0) e
  dsimp only [Levels.path] at eq
  rw [dw,hz] at eq
  have hh := (ZMod.natCast_eq_zero_iff _ m).mpr hi
  push_cast at hh
  rw [eq] at hh
  have h1 : (m:ℤ) ∣ 2*z+1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast;exact hh)
  have h2 := Int.natAbs_dvd_natAbs.mpr h1
  rw [Int.natAbs_natCast] at h2
  exact mk.not_ge (Nat.le_of_dvd (by unfold k;omega) h2)

def edgeSet (n : ℕ) (x : Bits) : Set Root := chooseEdges (pos (levels n)) x

theorem closed (n : ℕ) (x : Bits) (g : Root) (hg : g ∉ edgeSet n x) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : Root →* H), f g ∉ f '' edgeSet n x := by
  obtain ⟨H,_,_,f,hf⟩ := detect_late n g
  obtain ⟨a,ha⟩ := eventually_atTop.mp hf
  let s := insert g (pos (levels n) '' Set.Iio a)
  obtain ⟨K,_,_,p,hp⟩ := finite_inj s (((Set.finite_Iio a).image _).insert _)
  refine ⟨H × K,inferInstance,inferInstance,f.prod p,?_⟩
  rintro ⟨_,⟨i,hi,rfl⟩,e⟩
  by_cases hh : a ≤ i
  · exact ha i hh (congrArg Prod.fst e)
  · exact hg ⟨i,hi,hp (Or.inr ⟨i,not_le.mp hh,rfl⟩) (Or.inl rfl) (congrArg Prod.snd e)⟩

end
end SpectralRadii.Walk
