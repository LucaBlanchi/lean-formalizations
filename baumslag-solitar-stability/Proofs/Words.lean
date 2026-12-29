module
public import Proofs.Lower
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical
variable {X : Type} [Fintype X]


inductive Letter | up | down | plus | minus deriving DecidableEq
open Letter

def rev : Letter → Letter
  | up => down | down => up | plus => minus | minus => plus

abbrev Word := List Letter
def Reduced (w : Word) := w.IsChain (fun x y => rev x ≠ y)

variable {G : Type} [Group G]
def val (A T : G) : Letter → G
  | up => T | down => T⁻¹ | plus => A | minus => A⁻¹

def read (A T : G) (w : Word) := (w.map (val A T)).prod

def Null (q : ℤ) (w : Word) := ∀ (H : Type) [Group H] (A T : H),
    T*A=A^q*T → read A T w = 1

@[simp] theorem app (A T : G) (u v : Word) :
    read A T (u++v) = read A T u * read A T v := by simp [read]

def WSet (q : ℤ) (δ : ℝ) : Set ℝ :=
  {b | ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (A T : Perm Y) (w : Word),
    dist (T*A) (A^q*T) ≤ δ ∧ w ≠ [] ∧ Reduced w ∧ Null q w ∧
    b = dist (read A T w) 1 / w.length}

def W (q : ℤ) (δ : ℝ) := sSup (WSet q δ)

theorem Wbdd (q : ℤ) (δ : ℝ) : BddAbove (WSet q δ) := by
  refine ⟨1,?_⟩
  rintro _ ⟨Y,_,_,A,T,w,_,hw,_,_,rfl⟩
  have p := List.length_pos_iff.mpr hw
  exact div_le_one_of_le₀ ((bounded _ _).trans (by exact_mod_cast p)) (by positivity)

def test (n : ℕ) : Word :=
  List.replicate n up ++ [plus] ++ List.replicate n down ++ [plus] ++
    List.replicate n up ++ [minus] ++ List.replicate n down ++ [minus]

theorem testlen (n : ℕ) : (test n).length = 4*n+4 := by simp [test]; omega

theorem testred (n : ℕ) (h : 0 < n) : Reduced (test n) := by
  have r (x : Letter) (m : ℕ) : Reduced (List.replicate m x) := by
    induction m with
    | zero => simp [Reduced]
    | succ m ih =>
      cases m with
      | zero => simp [Reduced]
      | succ m =>
        rw [List.replicate_succ,List.replicate_succ]
        rw [List.replicate_succ] at ih
        exact List.isChain_cons_cons.mpr ⟨by cases x <;> decide,ih⟩
  have hd (x : Letter) : (List.replicate n x).head? = some x := by
    cases n <;> simp_all [List.replicate_succ]
  have tl (x : Letter) : (List.replicate n x).getLast? = some x := by
    cases n <;> simp_all [List.replicate_succ']
  have r' := r up n
  have r'' := r down n
  unfold Reduced at *
  simp only [test,List.isChain_append,r',r'',List.getLast?_append,tl,hd]
  simp [rev]

theorem testread (A T : G) (n : ℕ) :
    read A T (test n) = (T^n*A*(T^n)⁻¹*A)*(A*(T^n*A*(T^n)⁻¹))⁻¹ := by
  simp only [test, app]
  simp [read,val,inv_pow]
  group

theorem testnull (q : ℤ) (n : ℕ) : Null q (test n) := by
  intro H i A T h
  have eq : T^n*A*(T^n)⁻¹=A^(q^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : MulAut.conj T A = A^q := by rw [MulAut.conj_apply,h,mul_inv_cancel_right]
      calc
        _ = MulAut.conj T (T^n*A*(T^n)⁻¹) := by rw [MulAut.conj_apply,pow_succ']; group
        _ = _ := by rw [ih,map_zpow,e,← zpow_mul,pow_succ']
  rw [testread,eq,(Commute.refl A |>.zpow_left (q^n)).eq,mul_inv_cancel]

theorem testdist (A T : Perm X) (n : ℕ) : dist (read A T (test n)) 1 = error A T n := by
  rw [testread,← right _ _ (A*(T^n*A*(T^n)⁻¹)),inv_mul_cancel_right,one_mul]
  rfl

open Real Filter Topology
theorem Wlower (q : ℤ) (hq : 2 ≤ q.natAbs) (b : ℝ) (hb : b < log q.natAbs/4) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), b ≤ log (1/δ) * W q δ := by
  filter_upwards [lower_scale q.natAbs b (by exact_mod_cast hq) hb] with δ hh
  obtain ⟨n,hn,he,l,hb',pos⟩ := hh
  obtain ⟨Y,i,p,A,T,hle,m⟩ := finite q hq n hn he
  have hr : 1/(4*(n:ℝ)+4) ≤ W q δ := by
    refine le_csSup (Wbdd _ _) ⟨Y,i,p,A,T,test n,hle.trans l,?_,testred n (by omega),testnull _ _,?_⟩
    · exact List.length_pos_iff.mp (by rw [testlen]; omega)
    rw [testdist,m,testlen]; push_cast; rfl
  have he' := (le_div_iff₀ (by positivity : 0 < 4*(n:ℝ)+4)).mpr hb'
  simpa [div_eq_mul_inv] using he'.trans
    (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hr pos.le :
      log (1/δ)/(4*n+4) ≤ log (1/δ) * W q δ)

end BSStability
