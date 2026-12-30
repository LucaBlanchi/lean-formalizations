module
public import Proofs.Pencil.LinePerm
public import Mathlib.Algebra.Module.ZMod
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
open scoped commutatorElement
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {b : Net K V W}

def central (b : Net K V W) (z : Dual K W) : Box b := ⟨0,z⟩
def point (b : Net K V W) (x : V) : Box b := ⟨x,0⟩

@[simp] theorem central_x (z : Dual K W) : (central b z).x = 0 := rfl
@[simp] theorem central_z (z : Dual K W) : (central b z).z = z := rfl
@[simp] theorem point_x (x : V) : (point b x).x = x := rfl
@[simp] theorem point_z (x : V) : (point b x).z = 0 := rfl

theorem central_add (u v : Dual K W) : central b (u+v) = central b u * central b v := by
  ext <;> simp

theorem pow_box (g : Box b) (n : ℕ) : g^n = ⟨n • g.x,n • g.z⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ,ih]
    ext <;> simp [add_smul,alt]

theorem comm (g h : Box b) : ⁅g,h⁆ = central b ((2:K) • bracket b g.x h.x) := by
  rw [commutatorElement_def]
  ext
  · simp
  · simp [alt,skew _ g.x h.x,two_mul]; abel

def Nondeg (b : Net K V W) := ∀ x, (∀ l, x ∈ radical (b l)) → x = 0

def Full (b : Net K V W) := ∀ l, (∀ x y, (b l).val x y = 0) → l = 0

theorem centre_iff (h2 : (2:K) ≠ 0) (hn : Nondeg b) (g : Box b) :
    g ∈ Subgroup.center (Box b) ↔ g.x = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    apply hn
    intro l
    rw [rad_iff]
    intro y
    have e := congrArg (fun u : Box b => u.z l) (h (point b y))
    simp [skew (b l) g.x y] at e
    apply (mul_eq_zero.mp (show (2:K) * (b l).val g.x y = 0 from ?_)).resolve_left h2
    rw [two_mul,← neg_eq_iff_add_eq_zero]
    exact e
  intro hx a
  ext <;> simp [hx,add_comm]

def centreEquiv (h2 : (2:K) ≠ 0) (hn : Nondeg b) : Subgroup.center (Box b) ≃ Dual K W where
  toFun g := g.val.z
  invFun z := ⟨central b z,(centre_iff h2 hn _).mpr rfl⟩
  left_inv g := Subtype.ext (Box.ext ((centre_iff h2 hn _).mp g.property).symm rfl)
  right_inv _ := rfl

theorem derived [FiniteDimensional K W] (h2 : (2:K) ≠ 0) (hn : Nondeg b) (hf : Full b) :
    commutator (Box b) = Subgroup.center (Box b) := by
  rw [commutator_def]
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro g _ h _
    rw [comm,centre_iff h2 hn]; rfl
  intro g hg
  have eg : g = central b g.z := Box.ext ((centre_iff h2 hn _).mp hg) rfl
  let S := Submodule.span K {z | ∃ x y, z = bracket b x y}
  have hs : g.z ∈ S := by
    by_contra he
    have hx : S.mkQ g.z ≠ 0 := fun e => he ((Submodule.Quotient.mk_eq_zero S).mp e)
    obtain ⟨f,hu⟩ := Projective.exists_dual_eq_one K hx
    obtain ⟨l,hl⟩ := (evalEquiv K W).surjective (f.comp S.mkQ)
    have ht (z : Dual K W) : z l = f (S.mkQ z) := DFunLike.congr_fun hl z
    have hz : l = 0 := by
      apply hf
      intro x y
      have hy : S.mkQ (bracket b x y) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
        (Submodule.subset_span ⟨x,y,rfl⟩)
      rw [← eval_bracket,ht,hy,map_zero]
    have ep := ht g.z
    rw [hu,hz,map_zero] at ep
    exact zero_ne_one ep
  suffices hh : ∀ a : K, central b (a • g.z) ∈ (⁅⊤,⊤⁆ : Subgroup (Box b)) by
    simpa [← eg] using hh 1
  generalize g.z = z at hs ⊢
  induction hs using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,y,rfl⟩ := hz
    intro a
    have he : central b (a • bracket b x y) = ⁅point b ((a/2) • x),point b y⁆ := by
      rw [comm]
      ext <;> simp
      field_simp
    rw [he]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  | zero => intro a; rw [smul_zero]; exact Subgroup.one_mem _
  | add _ _ _ _ u v =>
    intro a
    rw [smul_add,central_add]; exact Subgroup.mul_mem _ (u a) (v a)
  | smul a _ _ u => intro c; rw [smul_smul]; exact u _

end WordTests.Pencil
