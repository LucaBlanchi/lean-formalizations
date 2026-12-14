module

public import AiMath.QuantumAGZVendor.PaperLib.Computability.QueryComplexity.SymmetricExactQuery

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib Cslib.BitString PaperLib.QueryComplexity

/-- The low-weight version of THRESHOLD_{n−1}, before complementing the input. -/
def agzAtMostOne (n : ℕ) (x : BitString n) : Bool := decide (weight x≤1)

/-- A direct AIS induction for at most one true bit. The first query uses
the existing pair-finder on all but one input coordinate, with virtual true
padding. No classification theorem and no higher-modulus oracle is used. -/
theorem readout_atMostOne (n : ℕ) (hn : 3≤n) :
    ReadoutComputableInMod 2 (agzAtMostOne n) (n-1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m,hm⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩
    subst n
    have hm1 : 1≤m := by omega
    letI : NeZero m := ⟨by omega⟩
    letI : NeZero (m+1) := ⟨by omega⟩
    letI : NeZero (m+2) := ⟨by omega⟩
    let omitted : Fin (m+2) := 0
    let restEmb : Fin (m+1) ↪ Fin (m+2) := omitted.succAboveEmb
    let padLen := m-1
    have hpair := (readoutSpecInMod_aisPairFinder (m+1) padLen).subinstance restEmb
    have hstep : ReadoutComputableInMod 2 (agzAtMostOne (m+2)) (1+m) := by
      refine hpair.bind_fun fun a=>?_
      rcases a with _ | ⟨i,j⟩
      · let deleted : Fin (m+1) := 0
        let emb : Fin m ↪ Fin (m+2) := deleted.succAboveEmb.trans restEmb
        have hread := (readoutComputableInMod_full (exactFun m 0)).subinstance emb
        exact hread.weaken fun x b hb hspec=>by
          rw [hb]
          have hne : weight (x ∘restEmb)≠1 := by
            rw [weight_virtPad] at hspec
            dsimp [padLen] at hspec
            omega
          have h1 := weight_eq_weight_succAbove_add omitted x
          change weight x=weight (x ∘restEmb)+(if x omitted then 1 else 0) at h1
          have h2 := weight_eq_weight_succAbove_add deleted (x ∘restEmb)
          have hcomp : (x ∘restEmb) ∘deleted.succAbove=x ∘emb := rfl
          rw [hcomp] at h2
          change decide (weight (x ∘emb)=0)=decide (weight x≤1)
          apply decide_eq_decide.mpr
          cases hx : x omitted <;> cases hy : (x ∘restEmb) deleted <;>
            simp only [hx,hy,Bool.false_eq_true,ite_false,ite_true] at h1 h2 <;> omega
      · by_cases hi : i.val<m+1
        · by_cases hj : j.val<m+1
          · let i₁ : Fin (m+2) := restEmb ⟨i.val,hi⟩
            let j₁ : Fin (m+2) := restEmb ⟨j.val,hj⟩
            by_cases hij : i₁=j₁
            · exact ((readoutComputableInMod_const false).pad (Nat.zero_le m)).weaken
                fun x _ _ hspec=>by
                  exfalso
                  apply hspec
                  simpa [virtPad,hi,hj,i₁,j₁] using congrArg x hij
            · obtain ⟨j₂,hj₂⟩ := Fin.exists_succAbove_eq (show j₁≠i₁ from Ne.symm hij)
              let emb : Fin m ↪Fin (m+2) := j₂.succAboveEmb.trans i₁.succAboveEmb
              have hread := (readoutComputableInMod_full (exactFun m 0)).subinstance emb
              exact hread.weaken fun x b hb hspec=>by
                rw [hb]
                have hxij : x i₁≠x j₁ := by simpa [virtPad,hi,hj,i₁,j₁] using hspec
                have hw : weight x=weight (x ∘emb)+1 := by
                  have h1 := weight_eq_weight_succAbove_add i₁ x
                  have h2 := weight_eq_weight_succAbove_add j₂ (x ∘i₁.succAbove)
                  have hcomp : (x ∘i₁.succAbove) ∘j₂.succAbove=x ∘emb := rfl
                  have hlast : (x ∘i₁.succAbove) j₂=x j₁ := by
                    change x (i₁.succAbove j₂)=x j₁
                    rw [hj₂]
                  rw [h2,hcomp,hlast] at h1
                  cases hxi : x i₁ <;> cases hxj : x j₁ <;> simp_all
                change decide (weight (x ∘emb)=0)=decide (weight x≤1)
                rw [hw]
                exact decide_eq_decide.mpr (by omega)
          · have hm2 : 2≤m := by
              have hjlt := j.isLt
              dsimp [padLen] at hjlt
              omega
            let i₁ : Fin (m+2) := restEmb ⟨i.val,hi⟩
            have hrec := (ih (m+1) (by omega) (by omega)).subinstance i₁.succAboveEmb
            have hT : m+1-1=m := by omega
            rw [hT] at hrec
            exact hrec.weaken fun x b hb hspec=>by
              rw [hb]
              have hxi : x i₁=false := by
                have hxne : x i₁≠true := by simpa [virtPad,hi,hj,i₁] using hspec
                exact Bool.eq_false_iff.mpr hxne
              have hw : weight x=weight (x ∘i₁.succAbove) := by
                simpa [hxi] using weight_eq_weight_succAbove_add i₁ x
              simp only [agzAtMostOne,hw]
              rfl
        · by_cases hj : j.val<m+1
          · have hm2 : 2≤m := by
              have hilt := i.isLt
              dsimp [padLen] at hilt
              omega
            let j₁ : Fin (m+2) := restEmb ⟨j.val,hj⟩
            have hrec := (ih (m+1) (by omega) (by omega)).subinstance j₁.succAboveEmb
            have hT : m+1-1=m := by omega
            rw [hT] at hrec
            exact hrec.weaken fun x b hb hspec=>by
              rw [hb]
              have hxj : x j₁=false := by
                have hxne : true≠x j₁ := by simpa [virtPad,hi,hj,j₁] using hspec
                exact Bool.eq_false_iff.mpr hxne.symm
              have hw : weight x=weight (x ∘j₁.succAbove) := by
                simpa [hxj] using weight_eq_weight_succAbove_add j₁ x
              simp only [agzAtMostOne,hw]
              rfl
          · exact ((readoutComputableInMod_const false).pad (Nat.zero_le m)).weaken
              fun x _ _ hspec=>by
                exfalso
                apply hspec
                simp [virtPad,hi,hj]
    have hT : 1+m=m+2-1 := by omega
    rwa [hT] at hstep

/-- THRESHOLD_{n−1} is computable with n−1 standard binary-oracle queries
for n≥3. The excluded n=2 case is OR₂ and needs two exact queries. -/
theorem readout_threshold_predecessor (n : ℕ) (hn : 3≤n) :
    ReadoutComputableInMod 2 (fun x : BitString n=>decide (n-1≤weight x)) (n-1) := by
  have h := (readout_atMostOne n hn).compNot
  have he : (fun x : BitString n=>agzAtMostOne n (fun i=>!x i))=
      (fun x : BitString n=>decide (n-1≤weight x)) := by
    funext x
    have hw : weight (fun i : Fin n=>!x i)=n-weight x := by simpa using weight_not x
    have hbound := weight_le_length x
    simp only [agzAtMostOne,hw]
    exact decide_eq_decide.mpr (by omega)
  rwa [he] at h

#print axioms readout_atMostOne
#print axioms readout_threshold_predecessor
end AiMath.Quantum
