module
public import Proofs.Cyclic
public import Proofs.Mean
public import Mathlib.GroupTheory.IsPerfect
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Two
open Function Classical Set

open scoped commutatorElement

structure W (G : Type) where
  z : ℤ
  v : ℤ → G
variable {G : Type} [Group G]

omit [Group G] in
@[ext] theorem W.ext {a b : W G} (hz : a.z=b.z) (hv : ∀ i, a.v i=b.v i) : a=b := by
  cases a;cases b;congr;exact funext hv

instance : Mul (W G) where
  mul a b := ⟨a.z+b.z,fun i => a.v i * b.v (i+a.z)⟩
instance : One (W G) where
  one := ⟨0,fun _ => 1⟩
instance : Inv (W G) where
  inv a := ⟨-a.z,fun i => (a.v (i-a.z))⁻¹⟩
@[simp] theorem zmul (a b : W G) : (a*b).z=a.z+b.z := rfl
@[simp] theorem zinv (a : W G) : (a⁻¹).z = -a.z := rfl
@[simp] theorem zone : (1:W G).z=0 := rfl
@[simp] theorem vmul (a b : W G) (i : ℤ) : (a*b).v i=a.v i*b.v (i+a.z) := rfl
@[simp] theorem vinv (a : W G) (i : ℤ) : (a⁻¹).v i=(a.v (i-a.z))⁻¹ := rfl
@[simp] theorem vone (i : ℤ) : (1:W G).v i=1 := rfl

instance : Group (W G) where
  mul_assoc a b c := by apply W.ext <;> simp [add_assoc,mul_assoc]
  one_mul a := by apply W.ext <;> simp
  mul_one a := by apply W.ext <;> simp
  inv_mul_cancel a := by apply W.ext <;> simp [sub_eq_add_neg]

def shift (i : ℤ) : W G := ⟨i,fun _ => 1⟩

def lamp : (ℤ → G) →* W G := MonoidHom.mk' (fun f => ⟨0,f⟩)
  (by intro a b;apply W.ext <;> simp)

def diag : G →* W G := MonoidHom.mk' (fun a => lamp (fun _ => a))
  (fun a b => map_mul lamp (fun _ => a) (fun _ => b))

theorem diag_inj : Injective (diag : G → W G) :=
  fun _ _ h => congrArg (fun x => x.v 0) h

theorem shift_add (i j : ℤ) : shift (G:=G) (i+j)=shift i * shift j := by
  apply W.ext <;> simp [shift]

theorem shift_zpow (i : ℤ) : shift (G:=G) i = (shift 1)^i := by
  let t : Multiplicative ℤ →* W G := MonoidHom.mk' (fun a => shift a.toAdd)
    (fun _ _ => shift_add _ _)
  have he := map_zpow t (Multiplicative.ofAdd 1) i
  have hh : (Multiplicative.ofAdd (1:ℤ))^i = Multiplicative.ofAdd i := by
    apply Multiplicative.toAdd.injective;simp
  rw [hh] at he;exact he

theorem translated {S : Subgroup (W G)} (hs : shift 1 ∈ S) {f : ℤ → G}
    (h : lamp f ∈ S) (n : ℤ) : lamp (fun i => f (i+n)) ∈ S := by
  have hn := S.zpow_mem hs n
  rw [← shift_zpow] at hn
  have e : lamp (fun i => f (i+n))=shift n*lamp f*(shift n)⁻¹ := by
    apply W.ext
    · simp [shift];rfl
    · intro i;simp [shift];rfl
  rw [e];exact S.mul_mem (S.mul_mem hn h) (S.inv_mem hn)

variable {q : Dual G} {d : ℝ}

def Good (q : Dual G) (h : QM d q) : Subgroup (W G) where
  carrier := {g | Small (fun i => q (atom (g.v i)))}
  one_mem' := small_iff.mpr ⟨0,by simp [h.one]⟩
  mul_mem' := by
    intro a b ha hb
    obtain ⟨u,hu⟩ := small_iff.mp ha
    obtain ⟨w,hw⟩ := small_iff.mp hb
    apply small_iff.mpr
    refine ⟨u+w+d,fun i => ?_⟩
    rw [vmul,abs_le];constructor <;> linarith [abs_le.mp (hu i),abs_le.mp (hw (i+a.z)),
      abs_le.mp (h.defect (a.v i) (b.v (i+a.z)))]
  inv_mem' := by
    intro a ha
    obtain ⟨u,hu⟩ := small_iff.mp ha
    refine small_iff.mpr ⟨u,fun i => ?_⟩
    rw [vinv,← zpow_neg_one,h.power]
    simpa using hu (i-a.z)

theorem lifted (h : QM d q) (hd : 0 ≤ d) {S : Subgroup (W G)} (hs : S ≤ Good q h) :
    ∃ r : Dual S, QM d r ∧ ∀ g : S, ∀ x : G, (g:W G) = diag x → r (atom g)=q (atom x) := by
  obtain ⟨μ,hμ⟩ := exists_mean
  let π : S →* Multiplicative ℤ := MonoidHom.mk' (fun g => Multiplicative.ofAdd g.val.z) (fun _ _ => rfl)
  let f (g : S) (i : ℤ) := q (atom (g.val.v i))
  let F (g : S) := μ (f g)
  have hb : Bound F d := by
    intro a b
    have e := hμ.shift (f b) (hs b.property) a.val.z
    unfold F
    rw [← e,← map_add,← map_sub]
    apply hμ.bound
    intro i
    exact h.defect _ _
  have hh (g : S) (hg : π g=1) (n : ℕ) : F (g^n)=n*F g := by
    have hz : g.val.z=0 := congrArg Multiplicative.toAdd hg
    have he (m : ℕ) (i : ℤ) : ((g^m : S):W G).v i=(g.val.v i)^m := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ',Subgroup.coe_mul,vmul,hz,add_zero,ih,pow_succ']
    have E : f (g^n) = (n:ℝ) • f g := by
      funext i;change q (atom _) = _;rw [he,← zpow_natCast,h.power,Int.cast_natCast];rfl
    unfold F;rw [E,map_smul,smul_eq_mul]
  obtain ⟨p,hp,hb',he⟩ := cyclic π F hd hb hh
  refine ⟨_,dual_of_homog hp hb',?_⟩
  intro g x e
  have hg : π g=1 := by change Multiplicative.ofAdd g.val.z=1;rw [e];rfl
  simp only [atom,Finsupp.linearCombination_single,one_smul,he g hg]
  have eg : f g = fun _ => q (atom x) := by funext i;unfold f;rw [e];rfl
  exact (congrArg μ eg).trans (hμ.fixed _)

end DiagonalAmalgam.Two
end
