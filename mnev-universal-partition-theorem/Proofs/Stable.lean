module

public import Proofs.Bridge
public import Proofs.Encoding

@[expose] public noncomputable section

namespace Mnev.Layout
open Side Geometry
variable {N K W : Type} [Fintype W] [Fintype K] {c : Circuit W N K}

lemma recovers (s : System c) : decode (baseUnit c) (readout c) (affine s) = source c s.base :=
  extraction _ (fun b => coord_pt _ (s.base.property.pos b)) s.base.property.origin

lemma recover {x : Mark W K → ℝ} (h : Run (program c) x) (a : Rules c ⊕ K → Scale)
    (d : Drawing level x (liftW h.blocks a) (x ⊤)) {σ : K → Ordering}
    {χ : Space c → Space c → Space c → Ordering}
    (m : Match (program c) (h.image a) σ χ)
    {p : Space c → ℝ × ℝ} (g : Realizes (bar ⊥) pole tip χ p) :
    ∃ s : System c, affine s = p := by
  have frame : Framed (lift ∘ p) := by
    refine ⟨?_,?_,?_⟩ <;> simp [g.1,g.2.1,g.2.2,lift,U,V,P,I]
  have z : Signs (lift ∘ p) = χ := by
    funext i j k
    simp only [Signs,Function.comp_apply,orient_lift,g.2.2.2]
  have eq : Match (program c) (h.image a) σ (Signs (lift ∘ p)) := z.symm ▸ m
  have n := normalize frame eq
  let r := n.execute.1
  have ee : Match (program c) (h.image a) σ (Signs (r.image n.param)) := by
    rw [show r.image n.param = calibrated (lift ∘ p) from n.identify]
    exact n.matchSigns
  have d' := normal_shadow d ee
  refine ⟨⟨⟨_,r⟩,n.param,shadow_accepted _ d'⟩,?_⟩
  funext i
  have hw : 0 < (r.image n.param i).w := d'.weight i
  change (r.image n.param i).pt = _
  rw [show r.image n.param = calibrated (lift ∘ p) from n.identify] at hw ⊢
  let t := normalizer (lift ∘ p) i
  have w : (calibrated (lift ∘ p) i).w = t := by
    simp only [calibrated,Function.comp_apply,scl,lift,H.w,t]; ring
  rw [w] at hw
  unfold H.pt
  rw [w]
  change (t * (p i).1 / t,t * (p i).2 / t) = p i
  field_simp

lemma stable [Fintype N] {f : K → MvPolynomial N ℤ} (C : Compiler c f) :
    ∃ χ, Encoded χ ∧ Partition f (bar ⊥) pole tip (baseUnit c) (readout c) (program c).triples χ ∧
        Stable f (bar ⊥) pole tip (baseUnit c) (readout c) χ := by
  obtain ⟨x,h,_⟩ := compile C 0
  obtain ⟨a,d⟩ := draw h.blocks h.mono h.pos (fun _ => h.mono.monotone le_top)
  choose χ m loc full using h.tables a d
  have part := compiler_tables C h a d χ m loc full
  refine ⟨χ,Table.encoded h d m part.axioms,part,System c,affine,(fun s => source c s.base),allVars c,?_,?_,recovers,
    all_steps C,forward C,backward⟩
  · intro y
    obtain ⟨x',r,t⟩ := compile C y
    obtain ⟨s,e⟩ := State.onto (q := pieces) (L := fun m : Model c => m.val ⊤)
      (fun m => m.property.pos _) ⟨x',r⟩
    exact ⟨s,by dsimp only; rw [e]; exact t⟩
  intro σ p
  constructor
  · intro g
    obtain ⟨s,rfl⟩ := recover h a d (m σ) g
    refine ⟨s,rfl,?_⟩
    dsimp only
    rw [← recovers]
    exact (part.2.2.2.2.2.2.2.1 _ _ g).2
  rintro ⟨s,rfl,hs⟩
  let r := s.base.property
  have he : Signs (r.image s.param) = χ σ := by
    apply full
    refine ⟨frame_agree (shade s) d.shadow (r.fit h),?_⟩
    intro k _ _ _
    rw [r.sign,measured r,← C.evaluate _ (ok r)]
    exact hs k
  exact he ▸ Run.realizes (h := r) (shade s)

end Mnev.Layout
