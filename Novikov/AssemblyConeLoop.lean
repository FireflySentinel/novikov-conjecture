module

public import Novikov.StableHurewiczKernel
import all Novikov.ProjectiveStableHurewicz

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped Classical Simplicial TensorProduct

namespace Novikov

open AdditiveAdjoint

theorem edgeFaces_common {S : SemiSimplexCategory} (f g : S ⟶ ⦋1⦌ₛ)
    (h : f ≫ semiSimplexFace (0 : Fin 3)=g ≫ semiSimplexFace (1 : Fin 3)) :
    ∃ u : S ⟶ ⦋0⦌ₛ, f=u ≫ semiSimplexFace (0 : Fin 2) ∧ g=u ≫ semiSimplexFace (0 : Fin 2) := by
  obtain ⟨m⟩ := S
  have hp (x : Fin (m+1)) :
      SemiSimplexCategory.homEquiv f x=1 ∧ SemiSimplexCategory.homEquiv g x=1 := by
    have hx := congrArg (fun t => SemiSimplexCategory.homEquiv t x) h
    simp only [SemiSimplexCategory.homEquiv_comp,semiSimplexFace,Equiv.apply_symm_apply] at hx
    change (0 : Fin 3).succAbove (SemiSimplexCategory.homEquiv f x)=
      (1 : Fin 3).succAbove (SemiSimplexCategory.homEquiv g x) at hx
    generalize SemiSimplexCategory.homEquiv f x=a at hx
    generalize SemiSimplexCategory.homEquiv g x=b at hx
    fin_cases a <;> fin_cases b <;> first
      | exact ⟨rfl,rfl⟩
      | exact absurd hx (by decide)
  have hm : m=0 := by
    by_contra hm
    have h01 := (SemiSimplexCategory.homEquiv f).strictMono
      (show (0 : Fin (m+1)) < Fin.last m from Fin.pos_of_ne_zero (by
        intro e
        exact hm (congrArg Fin.val e)))
    rw [(hp _).1,(hp _).1] at h01
    exact lt_irrefl _ h01
  subst hm
  refine ⟨𝟙 _,?_,?_⟩
  all_goals
    rw [Category.id_comp]
    apply SemiSimplexCategory.hom_ext
    ext x
    have hx : x=0 := Fin.fin_one_eq_zero x
    subst x
  · exact congrArg Fin.val (hp 0).1
  · exact congrArg Fin.val (hp 0).2

theorem semiSimplexFace_cancel {m n : ℕ} (i : Fin (n+2)) (f g : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ)
    (h : f ≫ semiSimplexFace i=g ≫ semiSimplexFace i) : f=g := by
  apply SemiSimplexCategory.hom_ext
  apply DFunLike.ext
  intro x
  have hx := congrArg (fun t => SemiSimplexCategory.homEquiv t x) h
  simp only [SemiSimplexCategory.homEquiv_comp,semiSimplexFace,Equiv.apply_symm_apply] at hx
  exact i.succAbove_right_injective hx

variable {C : Type} [Category.{0} C] [Preadditive C] (d : AdditiveAdjoint C)

theorem stageEdge_filling (k : ℤ) (e₀ e₁ : stageAd d k 1)
    (h₀ : projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (0 : Fin 2)) e₀ =
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (0 : Fin 2)) e₁) :
    ∃ σ : stageAd d k 2,
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (0 : Fin 3)) σ=e₀ ∧
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (1 : Fin 3)) σ=e₁ := by
  have hc : ∀ (j j' : Fin 3), j ≠ 2 → j' ≠ 2 → ∀ (S : SemiSimplexCategory) (f g : S ⟶ ⦋1⦌ₛ),
      f ≫ semiSimplexFace j = g ≫ semiSimplexFace j' →
        projectiveAdRestriction d.matrixAdjointData f (![e₀,e₁,e₀] j) =
          projectiveAdRestriction d.matrixAdjointData g (![e₀,e₁,e₀] j') := by
    have h01 (S : SemiSimplexCategory) (f g : S ⟶ ⦋1⦌ₛ)
        (h : f ≫ semiSimplexFace (0 : Fin 3)=g ≫ semiSimplexFace (1 : Fin 3)) :
        projectiveAdRestriction d.matrixAdjointData f e₀=
          projectiveAdRestriction d.matrixAdjointData g e₁ := by
      obtain ⟨u,rfl,rfl⟩ := edgeFaces_common f g h
      rw [← projectiveAdRestriction_comp,← projectiveAdRestriction_comp,h₀]
    have hs (j : Fin 3) (y : stageAd d k 1) (S : SemiSimplexCategory) (f g : S ⟶ ⦋1⦌ₛ)
        (h : f ≫ semiSimplexFace j=g ≫ semiSimplexFace j) :
        projectiveAdRestriction d.matrixAdjointData f y=
          projectiveAdRestriction d.matrixAdjointData g y := by
      obtain ⟨m⟩ := S
      rw [semiSimplexFace_cancel j f g h]
    intro j j' hj hj' S f g h
    fin_cases j <;> fin_cases j'
    · exact hs 0 _ S f g h
    · exact h01 S f g h
    · exact absurd rfl hj'
    · exact (h01 S g f h.symm).symm
    · exact hs 1 _ S f g h
    · exact absurd rfl hj'
    · exact absurd rfl hj
    · exact absurd rfl hj
    · exact absurd rfl hj
  obtain ⟨σ,hσ⟩ := stageKan d k 1 2 ![e₀,e₁,e₀] hc
  exact ⟨σ,hσ 0 (by decide),hσ 1 (by decide)⟩

theorem stageEdge_difference_filling (H : ProjectiveHomUniqueHalf (C := Mat_ C))
    (J : d.matrixAdjointData.ProjectiveImaginary) (k : ℤ) (e₀ e₁ : stageAd d (k+1) 1)
    (h₀ : projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (0 : Fin 2)) e₀ =
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (0 : Fin 2)) e₁)
    (h₁ : projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (1 : Fin 2)) e₀ =
      stageZero d (k+1) 0)
    (h₂ : projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (1 : Fin 2)) e₁ =
      stageZero d (k+1) 0)
    (y : (canonicalProjectiveStableData d).stableChains.X (-k+1))
    (hy : (canonicalProjectiveStableData d).stableChains.d (-k+1) (-k) y=
      (canonicalProjectiveStableData d).stableGenerator (k+1) 1 (-k) (by omega) e₀ -
        (canonicalProjectiveStableData d).stableGenerator (k+1) 1 (-k) (by omega) e₁) :
    ∃ (σ : stageAd d (k+1) 2) (B : stageAd d k 0),
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (0 : Fin 3)) σ=e₀ ∧
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (1 : Fin 3)) σ=e₁ ∧
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace (2 : Fin 3)) σ=
        coneProjectiveAdAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
          (canonicalZeroProjectiveChain_isZero C) B ∧
      (1:ℚ) ⊗ₜ[ℤ] projectiveAdVertexClass d.matrixAdjointData k B=0 := by
  let P := canonicalProjectiveStableData d
  let D := d.matrixAdjointData
  let z := canonicalZeroProjectiveChain C
  let hz := canonicalZeroProjectiveChain_isZero C
  obtain ⟨σ,hσ₀,hσ₁⟩ := stageEdge_filling d (k+1) e₀ e₁ h₀
  let f := projectiveAdRestriction D (semiSimplexFace (2 : Fin 3)) σ
  have hf₀ : projectiveAdRestriction D (semiSimplexFace (0 : Fin 2)) f=stageZero d (k+1) 0 := by
    have he : semiSimplexFace (0 : Fin 2) ≫ semiSimplexFace (2 : Fin 3)=
        semiSimplexFace (1 : Fin 2) ≫ semiSimplexFace (0 : Fin 3) := by
      apply SemiSimplexCategory.hom_ext
      ext x
      have hx : x=0 := Fin.fin_one_eq_zero x
      subst x
      simp [semiSimplexFace,SemiSimplexCategory.homEquiv_comp,Fin.succAbove,Fin.lt_def]
    rw [projectiveAdRestriction_comp,he,← projectiveAdRestriction_comp,hσ₀,h₁]
  have hf₁ : projectiveAdRestriction D (semiSimplexFace (1 : Fin 2)) f=stageZero d (k+1) 0 := by
    have he : semiSimplexFace (1 : Fin 2) ≫ semiSimplexFace (2 : Fin 3)=
        semiSimplexFace (1 : Fin 2) ≫ semiSimplexFace (1 : Fin 3) := by
      apply SemiSimplexCategory.hom_ext
      ext x
      have hx : x=0 := Fin.fin_one_eq_zero x
      subst x
      simp [semiSimplexFace,SemiSimplexCategory.homEquiv_comp,Fin.succAbove,Fin.lt_def]
    rw [projectiveAdRestriction_comp,he,← projectiveAdRestriction_comp,hσ₁,h₂]
  have hbase : projectiveAdRestriction D (coneBase ⦋0⦌ₛ) f=zeroProjectiveAdAt D z hz (k+1) ⦋0⦌ₛ := by
    rw [← semiSimplexFace_coneBase]
    exact hf₁
  have hapex : projectiveAdRestriction D (coneApex ⦋0⦌ₛ) f=zeroProjectiveAdAt D z hz (k+1) ⦋0⦌ₛ := by
    rw [← semiSimplexFace_coneApex]
    exact hf₀
  obtain ⟨B,hB⟩ := coneProjectiveAdAt_of_base_apex D z hz f hbase hapex
  refine ⟨σ,B,hσ₀,hσ₁,hB.symm,?_⟩
  apply (stableHurewicz_injective_iff_vertex d H J k).mp (stableHurewicz_injective d H J k) B
  have hgf : P.stableGenerator (k+1) 1 (-k) (by omega) f=
      P.stableGenerator k 0 (-k) (by omega) B :=
    P.stableGenerator_suspension k 0 (-k) (by omega) B f (congrArg Subtype.val hB).symm
  have hb := P.stableGenerator_boundary_succ (k+1) 1 (-k+1) (-k) (by omega) (by omega) σ
  rw [Fin.sum_univ_three] at hb
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one,neg_one_sq,one_zsmul,
    neg_one_zsmul] at hb
  change P.stableChains.d (-k+1) (-k) (P.stableGenerator (k+1) 2 (-k+1) (by omega) σ)=
    P.stableGenerator (k+1) 1 (-k) (by omega) (projectiveAdRestriction D (semiSimplexFace (0 : Fin 3)) σ) +
    -P.stableGenerator (k+1) 1 (-k) (by omega) (projectiveAdRestriction D (semiSimplexFace (1 : Fin 3)) σ) +
    P.stableGenerator (k+1) 1 (-k) (by omega) f at hb
  rw [hσ₀,hσ₁,hgf,← sub_eq_add_neg,← hy] at hb
  have hB0 : P.stableChains.d (-k+1) (-k) (P.stableGenerator (k+1) 2 (-k+1) (by omega) σ-y)=
      P.stableGenerator k 0 (-k) (by omega) B := by
    rw [map_sub,hb,add_sub_cancel_left]
  let S := P.stableVertexShortComplex k
  have hcycle : S.g (P.stableGenerator k 0 (-k) (by omega) B)=0 :=
    P.stableGenerator_boundary_vertex k (-k) (by omega) B
  have hclass : ShortComplex.cycleClass S (P.stableGenerator k 0 (-k) (by omega) B) hcycle=0 := by
    apply (ShortComplex.cycleClass_zero_iff S _ hcycle).mpr
    have he : -k+1=1-k := by omega
    have transport (a b : ℤ) (hab : a=b) (ha : ((2:ℕ):ℤ)-(k+1)=a)
        (w : P.stableChains.X a) (v : P.stableChains.X (-k))
        (h : P.stableChains.d a (-k) w=v) : ∃ u : P.stableChains.X b, P.stableChains.d b (-k) u=v := by
      subst b
      exact ⟨w,h⟩
    exact transport (-k+1) (1-k) he (by omega) _ _ hB0
  change (P.stableVertexDegreeHomologyIso k).inv (P.stableVertexHomologyClass k B)=0
  have hcls : P.stableVertexHomologyClass k B=0 := hclass
  rw [hcls,map_zero]

end Novikov
