module
public import Proofs.Pencil.Cards

@[expose] public noncomputable section
namespace WordTests.Wilson
open Function Module Pencil
open scoped Classical commutatorElement

variable {F K : Type} [Field F] [Field K] [Algebra F K] {L : Dual F K} {a b : K}

def det (x y : K × K) := x.1*y.2 - x.2*y.1

def ev (a : K) (l : F × F) : K := algebraMap F K l.1 + algebraMap F K l.2 * a

def form (L : Dual F K) (a : K) (l : F × F) : Form F (K × K) :=
  ⟨{ toFun := fun x => {
       toFun := fun y => L (ev a l * det x y)
       map_add' := by
         intro u v
         rw [show ev a l * det x (u+v) = ev a l * det x u + ev a l * det x v by
           simp only [det,Prod.fst_add,Prod.snd_add]; ring, map_add]
       map_smul' := by
         intro c u
         rw [show ev a l * det x (c • u) = c • (ev a l * det x u) by
           simp only [det,Prod.smul_fst,Prod.smul_snd]; simp only [Algebra.smul_def]; ring, map_smul]
         rfl }
     map_add' := by
       intro u v; apply LinearMap.ext; intro y
       change L (ev a l * det (u+v) y) = L (ev a l * det u y) + L (ev a l * det v y)
       rw [← map_add]; congr 1; simp only [det,Prod.fst_add,Prod.snd_add]; ring
     map_smul' := by
       intro c u; apply LinearMap.ext; intro y
       change L (ev a l * det (c • u) y) = c • L (ev a l * det u y)
       rw [← map_smul]; congr 1
       simp only [det,Prod.smul_fst,Prod.smul_snd]; simp only [Algebra.smul_def]; ring },
     fun x => by change L (ev a l * det x x) = 0; simp [det,mul_comm]⟩

def net (L : Dual F K) (a : K) : Net F (K × K) (F × F) where
  toFun := form L a
  map_add' := by
    intro u v; apply Subtype.ext; apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change L (ev a (u+v) * det x y) = L (ev a u * det x y) + L (ev a v * det x y)
    rw [← map_add]; congr 1; simp only [ev,Prod.fst_add,Prod.snd_add,map_add]; ring
  map_smul' := by
    intro c u; apply Subtype.ext; apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change L (ev a (c • u) * det x y) = c • L (ev a u * det x y)
    rw [← map_smul]; congr 1
    simp only [ev,Prod.smul_fst,Prod.smul_snd]; simp only [smul_eq_mul,Algebra.smul_def,map_mul]; ring

theorem br (x y : K × K) (l : F × F) :
    bracket (net L a) x y l = L (ev a l * det x y) := rfl

theorem fst (x y : K × K) :
    bracket (net L a) x y (1,0) = L (det x y) := by rw [br]; simp [ev]
theorem snd (x y : K × K) :
    bracket (net L a) x y (0,1) = L (a * det x y) := by rw [br]; simp [ev]

theorem nonzero (hl : L ≠ 0) : ∃ t, L t ≠ 0 :=
  by by_contra! h; exact hl (LinearMap.ext h)

theorem det_sur {x : K × K} (hx : x ≠ 0) : Surjective (det x) := by
  intro u
  by_cases h : x.1 = 0
  · have g : x.2 ≠ 0 := fun e => hx (Prod.ext h e)
    exact ⟨(-u / x.2,0),by simp [det]; field_simp⟩
  exact ⟨(0,u / x.1),by simp [det]; field_simp⟩

theorem nd (hl : L ≠ 0) (a : K) : Nondeg (net L a) := by
  intro x h
  by_contra hx
  obtain ⟨t,ht⟩ := nonzero hl
  obtain ⟨y,rfl⟩ := det_sur hx t
  exact ht ((fst (L := L) (a := a) x y).symm.trans ((rad_iff _ _).mp (h _) y))

def Outside (F : Type) [Field F] [Algebra F K] (a : K) := ∀ c, algebraMap F K c ≠ a

theorem faithful (ha : Outside F a) (l : F × F) (e : ev a l = 0) : l = 0 := by
  by_cases h : l.2 = 0
  · exact Prod.ext (by simpa [ev,h] using e) h
  apply (ha (-l.1 / l.2)).elim
  rw [map_div₀,map_neg,div_eq_iff (by simpa using h),mul_comm]
  exact (eq_neg_of_add_eq_zero_right e).symm

theorem full (hl : L ≠ 0) (ha : Outside F a) : Full (net L a) := by
  intro l h
  apply faithful ha
  by_contra e
  obtain ⟨t,ht⟩ := nonzero hl
  have hh : L (ev a l * (t / ev a l)) = 0 := by simpa [det] using
    (show L (ev a l * det (1,0) (0,t / ev a l)) = 0 from h (1,0) (0,t / ev a l))
  rw [mul_div_cancel₀ _ e] at hh
  exact ht hh

end WordTests.Wilson
