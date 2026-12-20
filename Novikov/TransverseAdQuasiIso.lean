module

public import Novikov.TransverseAdModel
public import Novikov.ChainStrictification
public import Mathlib.Algebra.Category.ModuleCat.Products

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
  Opposite HomologicalComplex OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.Analysis
open scoped Simplicial

namespace Novikov

theorem quasiIso_of_cycles {R : Type} [Ring R] {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (φ : K ⟶ L)
    (surj : ∀ (p : ℕ) (c : L.X p), L.d p (p-1) c = 0 →
      ∃ z : K.X p, K.d p (p-1) z = 0 ∧ ∃ b : L.X (p+1), φ.f p z = c + L.d (p+1) p b)
    (inj : ∀ (p : ℕ) (z : K.X p), K.d p (p-1) z = 0 → ∀ b : L.X (p+1), φ.f p z = L.d (p+1) p b →
      ∃ w : K.X (p+1), K.d (p+1) p w = z) : QuasiIso φ := by
  refine (quasiIso_iff _).mpr fun p => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    ((ConcreteCategory.isIso_iff_bijective _).mpr ?_)
  have hnext : (ComplexShape.down ℕ).next p = p-1 := by
    cases p with
    | zero => simp
    | succ p => simp
  have hπ : ∀ (M : ChainComplex (ModuleCat.{0} R) ℕ), Function.Surjective (M.homologyπ p) :=
    fun M => (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hi : ∀ (M : ChainComplex (ModuleCat.{0} R) ℕ), Function.Injective (M.iCycles p) :=
    fun M => (ModuleCat.mono_iff_injective _).mp inferInstance
  have hcyc : ∀ (M : ChainComplex (ModuleCat.{0} R) ℕ) (x : M.cycles p),
      M.d p (p-1) (M.iCycles p x) = 0 := fun M x =>
    ConcreteCategory.congr_hom (M.iCycles_d p (p-1)) x
  have hto : ∀ (M : ChainComplex (ModuleCat.{0} R) ℕ) (w : M.X (p+1)),
      M.iCycles p (M.toCycles (p+1) p w) = M.d (p+1) p w := fun M w =>
    ConcreteCategory.congr_hom (M.toCycles_i (p+1) p) w
  have hzero : ∀ (M : ChainComplex (ModuleCat.{0} R) ℕ) (x : M.cycles p),
      M.homologyπ p x = 0 ↔ ∃ w : M.X (p+1), M.toCycles (p+1) p w = x := by
    intro M x
    have e : (ShortComplex.mk (M.toCycles (p+1) p) (M.homologyπ p)
        (M.toCycles_comp_homologyπ _ _)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (M.homologyIsCokernel (p+1) p (by simp))
    constructor
    · exact (ShortComplex.moduleCat_exact_iff _).mp e x
    · rintro ⟨w, rfl⟩
      exact ConcreteCategory.congr_hom (M.toCycles_comp_homologyπ (p+1) p) w
  have hmap : ∀ x : K.cycles p, homologyMap φ p (K.homologyπ p x) =
      L.homologyπ p (cyclesMap φ p x) := fun x =>
    ConcreteCategory.congr_hom (homologyπ_naturality φ p) x
  have hcm : ∀ x : K.cycles p, L.iCycles p (cyclesMap φ p x) = φ.f p (K.iCycles p x) := fun x =>
    ConcreteCategory.congr_hom (cyclesMap_i φ p) x
  constructor
  · refine (injective_iff_map_eq_zero (homologyMap φ p).hom).mpr fun h hh => ?_
    obtain ⟨x, rfl⟩ := hπ K h
    change homologyMap φ p (K.homologyπ p x) = 0 at hh
    rw [hmap, hzero] at hh
    obtain ⟨b, hb⟩ := hh
    obtain ⟨w, hw⟩ := inj p (K.iCycles p x) (hcyc K x) b (by rw [← hcm, ← hb, hto])
    exact (hzero K x).mpr ⟨w, hi K (by rw [hto, hw])⟩
  · intro h
    obtain ⟨y, rfl⟩ := hπ L h
    obtain ⟨z, hz, b, hb⟩ := surj p (L.iCycles p y) (hcyc L y)
    let x : K.cycles p := K.cyclesMk (i := p) z (p-1) hnext hz
    have hx : K.iCycles p x = z := K.i_cyclesMk (i := p) z (p-1) hnext hz
    refine ⟨K.homologyπ p x, ?_⟩
    have hd : cyclesMap φ p x - y = L.toCycles (p+1) p b := by
      refine hi L ?_
      rw [map_sub, hcm, hx, hb, hto, add_sub_cancel_left]
    have h0 : L.homologyπ p (cyclesMap φ p x - y) = 0 := (hzero L _).mpr ⟨b, hd.symm⟩
    rw [map_sub, sub_eq_zero] at h0
    rw [hmap]
    exact h0

variable {Y : Type} [TopologicalSpace Y]

instance (X : Karoubi (PathMatrix Y)) : Projective ((pathYoneda Y).obj X) where
  factors {E F} g e _ := by
    obtain ⟨J, _, x, i, r, hr⟩ := exists_pathObj_decomposition X
    choose l hl using fun j => Projective.factors ((pathYoneda Y).map (i j) ≫ g) e
    refine ⟨∑ j, (pathYoneda Y).map (r j) ≫ l j, ?_⟩
    rw [Preadditive.sum_comp]
    calc ∑ j, ((pathYoneda Y).map (r j) ≫ l j) ≫ e
        = ∑ j, (pathYoneda Y).map (r j ≫ i j) ≫ g := Finset.sum_congr rfl fun j _ => by
          rw [Category.assoc, hl, CategoryTheory.Functor.map_comp, Category.assoc]
      _ = g := by
          rw [← Preadditive.sum_comp, ← (pathYoneda Y).map_sum, hr,
            CategoryTheory.Functor.map_id, Category.id_comp]

variable {Z : Type} [TopologicalSpace Z] (f : C(Z, Y))

instance (p : ℕ) : Projective ((coverChains f).X p) :=
  inferInstanceAs (Projective (∐ fun σ : C(Simplex p, Z) => coverComponent f σ))

section Evaluation

variable (y : (FundamentalGroupoid Y)ᵒᵖ) (p : ℕ)

def coverElement : (CoverSimplex f y.unop.as p →₀ ℂ) →ₗ[ℂ] (coverObj f p).obj y :=
  Finsupp.linearCombination ℂ fun a => ((coverInclusion f a.1).app y).hom (pathHom a.2)

theorem coverElement_single (a : CoverSimplex f y.unop.as p) :
    coverElement f y p (Finsupp.single a 1) =
      ((coverInclusion f a.1).app y).hom (pathHom a.2) := by
  rw [coverElement, Finsupp.linearCombination_single, one_smul]

open scoped Classical in
def coverEvaluationIso : (coverObj f p).obj y ≅
    ModuleCat.of ℂ (DirectSum (C(Simplex p, Z)) fun σ => (coverComponent f σ).obj y) :=
  preservesColimitIso ((evaluation _ _).obj y) (Discrete.functor fun σ => coverComponent f σ) ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso (F := Discrete.functor (fun σ => coverComponent f σ) ⋙
      (evaluation _ _).obj y) (G := Discrete.functor fun σ => (coverComponent f σ).obj y)
      fun _ => Iso.refl _) ≪≫
    ModuleCat.coprodIsoDirectSum fun σ : C(Simplex p, Z) => (coverComponent f σ).obj y

open scoped Classical in
theorem coverEvaluationIso_inclusion (σ : C(Simplex p, Z)) (w : (coverComponent f σ).obj y) :
    (coverEvaluationIso f y p).hom (((coverInclusion f σ).app y).hom w) =
      DirectSum.lof ℂ (C(Simplex p, Z)) (fun σ => (coverComponent f σ).obj y) σ w := by
  have h : (coverInclusion f σ).app y ≫ (coverEvaluationIso f y p).hom =
      ModuleCat.ofHom (DirectSum.lof ℂ (C(Simplex p, Z))
        (fun σ => (coverComponent f σ).obj y) σ) := by
    have h₁ : (coverInclusion f σ).app y ≫ (preservesColimitIso ((evaluation _ _).obj y)
        (Discrete.functor fun σ => coverComponent f σ)).hom =
          colimit.ι (Discrete.functor (fun σ => coverComponent f σ) ⋙ (evaluation _ _).obj y)
            ⟨σ⟩ :=
      ι_preservesColimitIso_hom ((evaluation _ _).obj y)
        (Discrete.functor fun σ => coverComponent f σ) ⟨σ⟩
    rw [coverEvaluationIso, Iso.trans_hom, Iso.trans_hom, reassoc_of% h₁,
      HasColimit.ι_isoOfNatIso_hom_assoc, Discrete.natIso_hom_app, Iso.refl_hom]
    exact (Category.id_comp _).trans (ModuleCat.ι_coprodIsoDirectSum_hom _ σ)
  exact ConcreteCategory.congr_hom h w

open scoped Classical in
def coverElementInverse : (coverObj f p).obj y ≃ₗ[ℂ] (CoverSimplex f y.unop.as p →₀ ℂ) :=
  (coverEvaluationIso f y p).toLinearEquiv ≪≫ₗ
    DFinsupp.mapRange.linearEquiv (fun σ : C(Simplex p, Z) =>
      (pathCombination y.unop.as (f (σ (FunctionSimplex.stdSimplex.vertex 0)))).symm) ≪≫ₗ
    (sigmaFinsuppLequivDFinsupp ℂ).symm

open scoped Classical in
theorem coverElementInverse_element (a : CoverSimplex f y.unop.as p) :
    coverElementInverse f y p (coverElement f y p (Finsupp.single a 1)) = Finsupp.single a 1 := by
  obtain ⟨σ, γ⟩ := a
  have h₁ : (pathCombination y.unop.as (f (σ (FunctionSimplex.stdSimplex.vertex 0)))).symm
      (pathHom γ) = Finsupp.single γ 1 := by
    rw [LinearEquiv.symm_apply_eq, pathCombination_single, one_smul]
  rw [coverElement_single, coverElementInverse, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_eq]
  have h₂ : (coverEvaluationIso f y p).toLinearEquiv
      (((coverInclusion f σ).app y).hom (pathHom γ)) =
      DirectSum.lof ℂ (C(Simplex p, Z)) (fun σ => (coverComponent f σ).obj y) σ (pathHom γ) :=
    coverEvaluationIso_inclusion f y p σ (pathHom γ)
  rw [h₂]
  refine (DFinsupp.mapRange_single (hf := fun _ => map_zero _)).trans ?_
  classical
  exact (congrArg (DFinsupp.single σ) h₁).trans
    (sigmaFinsuppEquivDFinsupp_single
      (⟨σ, γ⟩ : CoverSimplex f y.unop.as p) (1 : ℂ)).symm

theorem coverElement_bijective : Function.Bijective (coverElement f y p) := by
  have h : (coverElementInverse f y p).toLinearMap ∘ₗ coverElement f y p = LinearMap.id := by
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
    exact coverElementInverse_element f y p a
  have e : coverElement f y p = (coverElementInverse f y p).symm.toLinearMap := by
    refine LinearMap.ext fun c => (coverElementInverse f y p).injective ?_
    exact (LinearMap.congr_fun h c).trans ((coverElementInverse f y p).apply_symm_apply c).symm
  rw [e]
  exact (coverElementInverse f y p).symm.bijective

end Evaluation

theorem coverChains_d_element (y : (FundamentalGroupoid Y)ᵒᵖ) (p : ℕ)
    (z : CoverSimplex f y.unop.as (p+1) →₀ ℂ) :
    (((coverChains f).d (p+1) p).app y).hom (coverElement f y (p+1) z) =
      coverElement f y p (coverBoundary f y.unop.as p z) := by
  have h : (((coverChains f).d (p+1) p).app y).hom ∘ₗ coverElement f y (p+1) =
      coverElement f y p ∘ₗ coverBoundary f y.unop.as p := by
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
    change (((coverChains f).d (p+1) p).app y).hom (coverElement f y (p+1) (Finsupp.single a 1)) =
      coverElement f y p (coverBoundary f y.unop.as p (Finsupp.single a 1))
    rw [coverElement_single, coverBoundary, Finsupp.linearCombination_single, one_smul, map_sum,
      coverChains_d]
    have happ : ∀ w : (coverObj f (p+1)).obj y,
        ((∑ i : Fin (p+2), (-1 : ℤ)^i.val • coverMap f i.succAbove : coverObj f (p+1) ⟶
          coverObj f p).app y).hom w =
          ∑ i : Fin (p+2), (-1 : ℤ)^i.val • ((coverMap f i.succAbove).app y).hom w := fun w => by
      rw [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [NatTrans.app_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply]
    refine (happ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, coverElement_single, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
    congr 1
    have e := ConcreteCategory.congr_hom
      (NatTrans.congr_app (coverInclusion_map f i.succAbove a.1) y) (pathHom a.2)
    refine e.trans ?_
    change ((coverInclusion f (a.1.comp (simplexMap i.succAbove))).app y).hom
      (CategoryStruct.comp (pathHom a.2) (coverEdge f a.1 i.succAbove)) = _
    rw [coverEdge, ← pathHom_trans]
    rfl
  exact LinearMap.congr_fun h z

theorem coverElement_cycle (y : (FundamentalGroupoid Y)ᵒᵖ) (p : ℕ)
    (z : CoverSimplex f y.unop.as p →₀ ℂ) :
    (((coverChains f).d p (p-1)).app y).hom (coverElement f y p z) = 0 ↔
      z ∈ coverCycles f y.unop.as p := by
  cases p with
  | zero =>
    have h₀ : (coverChains f).d 0 (0-1) = 0 := (coverChains f).shape _ _ (by simp)
    rw [h₀]
    exact ⟨fun _ => Submodule.mem_top, fun _ => rfl⟩
  | succ p =>
    change (((coverChains f).d (p+1) p).app y).hom (coverElement f y (p+1) z) = 0 ↔
      coverBoundary f y.unop.as p z = 0
    rw [coverChains_d_element]
    exact map_eq_zero_iff _ (coverElement_bijective f y p).1

variable (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
  (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)

theorem coverChainComponent_element (y : (FundamentalGroupoid Y)ᵒᵖ) (p : ℕ)
    (z : CoverSimplex f y.unop.as p →₀ ℂ) :
    (show pathObj y.unop.as ⟶ K.X p from
      ((coverChainComponent f K v p).app y).hom (coverElement f y p z)).f =
      coverEvaluation f K v y.unop.as p z := by
  let val : (coverObj f p).obj y →ₗ[ℂ] (pathObj y.unop.as ⟶ K.X p) :=
    ((coverChainComponent f K v p).app y).hom
  let under : (pathObj y.unop.as ⟶ K.X p) →ₗ[ℂ] ((pathObj y.unop.as).X ⟶ (K.X p).X) :=
    { toFun := fun g => g.f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : under ∘ₗ val ∘ₗ coverElement f y p = coverEvaluation f K v y.unop.as p := by
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
    change under (val (coverElement f y p (Finsupp.single a 1))) =
      coverEvaluation f K v y.unop.as p (Finsupp.single a 1)
    rw [coverElement_single, coverEvaluation, Finsupp.linearCombination_single, one_smul]
    have e : coverInclusion f a.1 ≫ coverChainComponent f K v p = (pathYoneda Y).map (v p a.1) :=
      Sigma.ι_comp_desc _ _
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e y) (pathHom a.2)
    exact congrArg under e'
  exact LinearMap.congr_fun h z

variable (hv : ∀ (p : ℕ) (σ : C(Simplex (p+1), Z)),
    v (p+1) σ ≫ K.d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ v p (σ.comp (facet i))))

include hv in
theorem quasiIso_coverChainMap (hK : IsZero (K.X (-1))) (h : IsCoverModel f K v) :
    QuasiIso (coverChainMap f K v hv) := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun y => ?_
  have hd : ∀ p : ℕ, (naturalModule K).d (p+1) p = (pathYoneda Y).map (K.d ((p+1 : ℕ) : ℤ) p) :=
    fun p => ChainComplex.of_d (fun n : ℕ => (pathYoneda Y).obj (K.X n))
      (fun n : ℕ => (pathYoneda Y).map (K.d ((n+1 : ℕ) : ℤ) n)) p
  have hdL : ∀ (p : ℕ) (b : pathObj y.unop.as ⟶ K.X ((p+1 : ℕ) : ℤ)),
      (((naturalModule K).d (p+1) p).app y).hom b =
        (b ≫ K.d ((p+1 : ℕ) : ℤ) p : pathObj y.unop.as ⟶ K.X p) := fun p b => by
    rw [hd]
    rfl
  have hcycle : ∀ (p : ℕ) (c : pathObj y.unop.as ⟶ K.X p),
      (((naturalModule K).d p (p-1)).app y).hom c = 0 ↔ c ≫ K.d p ((p:ℤ)-1) = 0 := by
    intro p c
    cases p with
    | zero =>
      have h₀ : (naturalModule K).d 0 (0-1) = 0 :=
        (naturalModule K).shape _ _ (by simp)
      rw [h₀]
      exact ⟨fun _ => hK.eq_of_tgt _ _, fun _ => rfl⟩
    | succ p =>
      have e : ((p+1 : ℕ) : ℤ) - 1 = (p : ℤ) := by omega
      have e' : c ≫ K.d ((p+1 : ℕ) : ℤ) (((p+1 : ℕ) : ℤ)-1) = 0 ↔
          c ≫ K.d ((p+1 : ℕ) : ℤ) p = 0 := by
        rw [e]
      rw [e']
      change (((naturalModule K).d (p+1) p).app y).hom c = 0 ↔ _
      rw [hdL]
      exact Iff.rfl
  have hcover := coverElement_cycle f y
  refine quasiIso_of_cycles _ (fun p c hc => ?_) (fun p z hz b hb => ?_)
  · have hc' := (hcycle p c).mp hc
    obtain ⟨z, hz, b, hb⟩ := h.surjective y.unop.as p c hc'
    refine ⟨coverElement f y p z, (hcover p z).mpr hz, b, ?_⟩
    change ((coverChainComponent f K v p).app y).hom (coverElement f y p z) =
      (show ((naturalModule K).X p).obj y from c) + (((naturalModule K).d (p+1) p).app y).hom b
    rw [hdL]
    refine Karoubi.hom_ext _ _ ?_
    exact (coverChainComponent_element f K v y p z).trans hb
  · obtain ⟨z', rfl⟩ := (coverElement_bijective f y p).2 z
    have hb' : coverEvaluation f K v y.unop.as p z' =
        ((show pathObj y.unop.as ⟶ K.X ((p:ℤ)+1) from b) ≫ K.d ((p:ℤ)+1) p).f := by
      rw [← coverChainComponent_element f K v y p z']
      exact congrArg Karoubi.Hom.f (hb.trans (hdL p b))
    obtain ⟨w, hw⟩ := h.injective y.unop.as p z' ((hcover p z').mp hz) b hb'
    refine ⟨coverElement f y (p+1) w, ?_⟩
    change (((coverChains f).d (p+1) p).app y).hom (coverElement f y (p+1) w) =
      coverElement f y p z'
    rw [coverChains_d_element, hw]

theorem comp_inv_hom_cancel {W X V U : PathModule Y} (a : W ⟶ X) (b : X ⟶ V)
    (e : U ≅ V) : a ≫ (b ≫ e.inv) ≫ e.hom = a ≫ b := by
  rw [Category.assoc, e.inv_hom_id, Category.comp_id]

section Comparison

variable (hK : ∀ j : ℤ, j < 0 → IsZero (K.X j))

def naturalModuleExtendComponent (j : ℤ) :
    ((naturalModule K).extend naturalChainEmbedding).X j ⟶ (pathYoneda Y).obj (K.X j) :=
  match j with
  | .ofNat n => ((naturalModule K).extendXIso naturalChainEmbedding
      (naturalChainEmbedding_apply n)).hom
  | .negSucc _ => 0

def naturalModuleExtend : (naturalModule K).extend naturalChainEmbedding ⟶
    ((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).obj K where
  f j := naturalModuleExtendComponent K j
  comm' i j hij := by
    have h : j + 1 = i := hij
    subst h
    cases j with
    | ofNat m =>
      have hm : naturalChainEmbedding.f (m+1) = Int.ofNat m + 1 := naturalChainEmbedding_apply _
      have hm' : naturalChainEmbedding.f m = Int.ofNat m := naturalChainEmbedding_apply _
      have hd : (naturalModule K).d (m+1) m = (pathYoneda Y).map (K.d ((m+1 : ℕ) : ℤ) m) :=
        ChainComplex.of_d (fun n : ℕ => (pathYoneda Y).obj (K.X n))
          (fun n : ℕ => (pathYoneda Y).map (K.d ((n+1 : ℕ) : ℤ) n)) m
      have he := (naturalModule K).extend_d_eq naturalChainEmbedding hm hm'
      have h₁ : ((naturalModule K).extend naturalChainEmbedding).d (Int.ofNat m + 1) (Int.ofNat m) ≫
          ((naturalModule K).extendXIso naturalChainEmbedding hm').hom =
            ((naturalModule K).extendXIso naturalChainEmbedding hm).hom ≫
              (pathYoneda Y).map (K.d ((m+1 : ℕ) : ℤ) m) := by
        rw [he, hd]
        exact comp_inv_hom_cancel _ _ _
      exact h₁.symm
    | negSucc m =>
      have hz : IsZero ((((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).obj K).X
          (Int.negSucc m)) :=
        CategoryTheory.Functor.map_isZero (pathYoneda Y)
          (hK (Int.negSucc m) (Int.negSucc_lt_zero m))
      exact hz.eq_of_tgt _ _

include hK in
theorem isIso_naturalModuleExtend : IsIso (naturalModuleExtend K hK) := by
  have h (j : ℤ) : IsIso ((naturalModuleExtend K hK).f j) := by
    cases j with
    | ofNat n =>
      exact inferInstanceAs (IsIso ((naturalModule K).extendXIso naturalChainEmbedding
        (naturalChainEmbedding_apply n)).hom)
    | negSucc n =>
      have h₁ : IsZero (((naturalModule K).extend naturalChainEmbedding).X (Int.negSucc n)) :=
        (naturalModule K).isZero_extend_X naturalChainEmbedding _ fun q h => by
          rw [naturalChainEmbedding_apply] at h
          have := Int.negSucc_lt_zero n
          omega
      have h₂ : IsZero ((((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).obj K).X
          (Int.negSucc n)) :=
        (pathYoneda Y).map_isZero (hK _ (Int.negSucc_lt_zero n))
      exact ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components _

include hK in
theorem exists_extend_homotopyEquiv (C : ChainComplex (PathModule Y) ℕ)
    (hC : ∀ p, Projective (C.X p)) (φ : C ⟶ naturalModule K) [QuasiIso φ] :
    ∃ e : HomotopyEquiv (C.extend naturalChainEmbedding)
        (((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).obj K),
      e.hom = extendMap φ naturalChainEmbedding ≫ naturalModuleExtend K hK := by
  have _ := isIso_naturalModuleExtend K hK
  have hz : ∀ j : ℤ, j < 0 → IsZero ((C.extend naturalChainEmbedding).X j) := fun j hj =>
    C.isZero_extend_X naturalChainEmbedding j fun q h => by
      rw [naturalChainEmbedding_apply] at h
      omega
  have hp : ∀ j : ℤ, Projective ((C.extend naturalChainEmbedding).X j) := fun j => by
    by_cases hj : j < 0
    · exact Projective.of_iso ((hz j hj).iso (isZero_zero _)).symm inferInstance
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hj)
      have := hC n
      exact Projective.of_iso
        (C.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply n)).symm inferInstance
  have h₁ : QuasiIso (extendMap φ naturalChainEmbedding) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr inferInstance
  let Φ := extendMap φ naturalChainEmbedding ≫ naturalModuleExtend K hK
  have hΦ : QuasiIso Φ := inferInstanceAs (QuasiIso (_ ≫ _))
  refine homotopyEquivalences_of_quasiIso_reverse Φ 0 hp
    (fun j => inferInstanceAs (Projective ((pathYoneda Y).obj (K.X j))))
    hz (fun j hj => (pathYoneda Y).map_isZero (hK j hj)) ?_
  refine (quasiIso_iff _).mpr fun p => ?_
  rw [quasiIsoAt_iff' (restrictionMap Φ (reverseChainEmbedding 0)) (p-1) p (p+1) (by simp) (by simp)]
  have hp := (quasiIsoAt_iff' Φ (0-(p-1)) (0-p) (0-(p+1))
    (by rw [ChainComplex.prev]; omega) (by rw [ChainComplex.next]; omega)).mp inferInstance
  exact hp

include hv in
theorem exists_coverModel_homotopyEquiv (h : IsCoverModel f K v) :
    ∃ e : HomotopyEquiv ((coverChains f).extend naturalChainEmbedding)
        (((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).obj K),
      e.hom = extendMap (coverChainMap f K v hv) naturalChainEmbedding ≫
        naturalModuleExtend K hK := by
  have _ := quasiIso_coverChainMap f K v hv (hK (-1) (by omega)) h
  exact exists_extend_homotopyEquiv K hK _ (fun p => inferInstance) _

end Comparison

theorem cycles_of_quasiIso {R : Type} [Ring R] {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (φ : K ⟶ L) [QuasiIso φ] :
    (∀ (p : ℕ) (c : L.X p), L.d p (p-1) c = 0 →
      ∃ z : K.X p, K.d p (p-1) z = 0 ∧ ∃ b : L.X (p+1), φ.f p z = c + L.d (p+1) p b) ∧
    (∀ (p : ℕ) (z : K.X p), K.d p (p-1) z = 0 → ∀ b : L.X (p+1), φ.f p z = L.d (p+1) p b →
      ∃ w : K.X (p+1), K.d (p+1) p w = z) := by
  have key : ∀ p, Function.Bijective (homologyMap φ p) := fun p =>
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hnext : ∀ p, (ComplexShape.down ℕ).next p = p-1 := fun p => by
    cases p with
    | zero => simp
    | succ p => simp
  have hπ : ∀ (M : ChainComplex (ModuleCat.{0} R) ℕ) p, Function.Surjective (M.homologyπ p) :=
    fun M p => (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hi : ∀ (M : ChainComplex (ModuleCat.{0} R) ℕ) p, Function.Injective (M.iCycles p) :=
    fun M p => (ModuleCat.mono_iff_injective _).mp inferInstance
  have hcyc : ∀ (M : ChainComplex (ModuleCat.{0} R) ℕ) p (x : M.cycles p),
      M.d p (p-1) (M.iCycles p x) = 0 := fun M p x =>
    ConcreteCategory.congr_hom (M.iCycles_d p (p-1)) x
  have hto : ∀ (M : ChainComplex (ModuleCat.{0} R) ℕ) p (w : M.X (p+1)),
      M.iCycles p (M.toCycles (p+1) p w) = M.d (p+1) p w := fun M p w =>
    ConcreteCategory.congr_hom (M.toCycles_i (p+1) p) w
  have hzero : ∀ (M : ChainComplex (ModuleCat.{0} R) ℕ) p (x : M.cycles p),
      M.homologyπ p x = 0 ↔ ∃ w : M.X (p+1), M.toCycles (p+1) p w = x := by
    intro M p x
    have e : (ShortComplex.mk (M.toCycles (p+1) p) (M.homologyπ p)
        (M.toCycles_comp_homologyπ _ _)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (M.homologyIsCokernel (p+1) p (by simp))
    constructor
    · exact (ShortComplex.moduleCat_exact_iff _).mp e x
    · rintro ⟨w, rfl⟩
      exact ConcreteCategory.congr_hom (M.toCycles_comp_homologyπ (p+1) p) w
  have hmap : ∀ p (x : K.cycles p), homologyMap φ p (K.homologyπ p x) =
      L.homologyπ p (cyclesMap φ p x) := fun p x =>
    ConcreteCategory.congr_hom (homologyπ_naturality φ p) x
  have hcm : ∀ p (x : K.cycles p), L.iCycles p (cyclesMap φ p x) = φ.f p (K.iCycles p x) :=
    fun p x => ConcreteCategory.congr_hom (cyclesMap_i φ p) x
  constructor
  · intro p c hc
    let y : L.cycles p := L.cyclesMk (i := p) c (p-1) (hnext p) hc
    have hy : L.iCycles p y = c := L.i_cyclesMk (i := p) c (p-1) (hnext p) hc
    obtain ⟨h, hh⟩ := (key p).2 (L.homologyπ p y)
    obtain ⟨x, rfl⟩ := hπ K p h
    rw [hmap] at hh
    have h0 : L.homologyπ p (cyclesMap φ p x - y) = 0 := by rw [map_sub, hh, sub_self]
    obtain ⟨b, hb⟩ := (hzero L p _).mp h0
    refine ⟨K.iCycles p x, hcyc K p x, b, ?_⟩
    have hd := congrArg (L.iCycles p) hb
    rw [hto, map_sub, hcm, hy] at hd
    rw [hd, add_sub_cancel]
  · intro p z hz b hb
    let x : K.cycles p := K.cyclesMk (i := p) z (p-1) (hnext p) hz
    have hx : K.iCycles p x = z := K.i_cyclesMk (i := p) z (p-1) (hnext p) hz
    have h0 : homologyMap φ p (K.homologyπ p x) = 0 := by
      rw [hmap, hzero]
      exact ⟨b, hi L p (by rw [hto, hcm, hx, hb])⟩
    have h1 : K.homologyπ p x = 0 := (key p).1 (h0.trans (map_zero (homologyMap φ p).hom).symm)
    obtain ⟨w, hw⟩ := (hzero K p x).mp h1
    exact ⟨w, by rw [← hto, hw, hx]⟩

section Vertex

variable (φ : coverChains f ⟶ naturalModule K)

def chainMapVertex (p : ℕ) (σ : C(Simplex p, Z)) :
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p :=
  (pathYoneda Y).preimage (coverInclusion f σ ≫ φ.f p)

theorem map_chainMapVertex (p : ℕ) (σ : C(Simplex p, Z)) :
    (pathYoneda Y).map (chainMapVertex f K φ p σ) = coverInclusion f σ ≫ φ.f p :=
  (pathYoneda Y).map_preimage _

theorem chainMapVertex_boundary (p : ℕ) (σ : C(Simplex (p+1), Z)) :
    chainMapVertex f K φ (p+1) σ ≫ K.d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫
            chainMapVertex f K φ p (σ.comp (facet i))) := by
  refine (pathYoneda Y).map_injective ?_
  have hd : (naturalModule K).d (p+1) p = (pathYoneda Y).map (K.d ((p+1 : ℕ) : ℤ) p) :=
    ChainComplex.of_d (fun n : ℕ => (pathYoneda Y).obj (K.X n))
      (fun n : ℕ => (pathYoneda Y).map (K.d ((n+1 : ℕ) : ℤ) n)) p
  have h₁ : (pathYoneda Y).map (chainMapVertex f K φ (p+1) σ) ≫
      (pathYoneda Y).map (K.d ((p+1 : ℕ) : ℤ) p) =
        coverInclusion f σ ≫ (coverChains f).d (p+1) p ≫ φ.f p := by
    rw [map_chainMapVertex, ← hd]
    exact (Category.assoc _ _ _).trans (congrArg (coverInclusion f σ ≫ ·) (φ.comm (p+1) p))
  refine ((pathYoneda Y).map_comp _ _).trans (h₁.trans ?_)
  refine Eq.trans ?_ ((pathYoneda Y).map_sum _ _).symm
  rw [coverChains_d]
  refine (congrArg (coverInclusion f σ ≫ ·) (Preadditive.sum_comp _ _ _)).trans
    ((Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
  have h₂ : coverInclusion f σ ≫ coverMap f i.succAbove ≫ φ.f p =
      (pathYoneda Y).map (coverEdge f σ i.succAbove ≫
        chainMapVertex f K φ p (σ.comp (simplexMap i.succAbove))) := by
    rw [CategoryTheory.Functor.map_comp, map_chainMapVertex]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ.f p) (coverInclusion_map f i.succAbove σ)).trans (Category.assoc _ _ _))
  have h₃ : coverInclusion f σ ≫ ((-1 : ℤ)^i.val • coverMap f i.succAbove) ≫ φ.f p =
      (-1 : ℤ)^i.val • (coverInclusion f σ ≫ coverMap f i.succAbove ≫ φ.f p) := by
    refine (congrArg (coverInclusion f σ ≫ ·) (Preadditive.zsmul_comp _ _ _)).trans ?_
    exact Preadditive.comp_zsmul _ _ _
  exact h₃.trans ((congrArg (fun w => (-1 : ℤ)^i.val • w) h₂).trans
    (pathYoneda Y).map_zsmul.symm)

theorem coverChainMap_chainMapVertex :
    coverChainMap f K (chainMapVertex f K φ) (chainMapVertex_boundary f K φ) = φ := by
  refine HomologicalComplex.hom_ext _ _ fun p => Sigma.hom_ext _ _ fun σ => ?_
  exact (Sigma.ι_comp_desc (fun τ => (pathYoneda Y).map (chainMapVertex f K φ p τ)) σ).trans
    (map_chainMapVertex f K φ p σ)

theorem isCoverModel_chainMapVertex (hK : IsZero (K.X (-1))) [QuasiIso φ] :
    IsCoverModel f K (chainMapVertex f K φ) := by
  have hv := chainMapVertex_boundary f K φ
  have hφ : QuasiIso (coverChainMap f K (chainMapVertex f K φ) hv) := by
    rw [coverChainMap_chainMapVertex]
    infer_instance
  have hq (y : (FundamentalGroupoid Y)ᵒᵖ) := by
    have := (HomologicalComplex.quasiIso_iff_evaluation _).mp hφ y
    exact cycles_of_quasiIso ((((evaluation _ _).obj y).mapHomologicalComplex _).map
      (coverChainMap f K (chainMapVertex f K φ) hv))
  have hd : ∀ p : ℕ, (naturalModule K).d (p+1) p = (pathYoneda Y).map (K.d ((p+1 : ℕ) : ℤ) p) :=
    fun p => ChainComplex.of_d (fun n : ℕ => (pathYoneda Y).obj (K.X n))
      (fun n : ℕ => (pathYoneda Y).map (K.d ((n+1 : ℕ) : ℤ) n)) p
  have hdL : ∀ (y : (FundamentalGroupoid Y)ᵒᵖ) (p : ℕ)
      (b : pathObj y.unop.as ⟶ K.X ((p+1 : ℕ) : ℤ)),
      (((naturalModule K).d (p+1) p).app y).hom b =
        (b ≫ K.d ((p+1 : ℕ) : ℤ) p : pathObj y.unop.as ⟶ K.X p) := fun y p b => by
    rw [hd]
    rfl
  have hcycle : ∀ (y : (FundamentalGroupoid Y)ᵒᵖ) (p : ℕ) (c : pathObj y.unop.as ⟶ K.X p),
      (((naturalModule K).d p (p-1)).app y).hom c = 0 ↔ c ≫ K.d p ((p:ℤ)-1) = 0 := by
    intro y p c
    cases p with
    | zero =>
      have h₀ : (naturalModule K).d 0 (0-1) = 0 := (naturalModule K).shape _ _ (by simp)
      rw [h₀]
      exact ⟨fun _ => hK.eq_of_tgt _ _, fun _ => rfl⟩
    | succ p =>
      have e : ((p+1 : ℕ) : ℤ) - 1 = (p : ℤ) := by omega
      have e' : c ≫ K.d ((p+1 : ℕ) : ℤ) (((p+1 : ℕ) : ℤ)-1) = 0 ↔
          c ≫ K.d ((p+1 : ℕ) : ℤ) p = 0 := by
        rw [e]
      rw [e']
      change (((naturalModule K).d (p+1) p).app y).hom c = 0 ↔ _
      rw [hdL]
      exact Iff.rfl
  have hcover : ∀ (y : (FundamentalGroupoid Y)ᵒᵖ) (p : ℕ)
      (z : CoverSimplex f y.unop.as p →₀ ℂ),
      (((coverChains f).d p (p-1)).app y).hom (coverElement f y p z) = 0 ↔
        z ∈ coverCycles f y.unop.as p := fun y p z => coverElement_cycle f y p z
  constructor
  · intro y p c hc
    obtain ⟨z, hz, b, hb⟩ := (hq (op ⟨y⟩)).1 p c ((hcycle (op ⟨y⟩) p c).mpr hc)
    obtain ⟨z', rfl⟩ := (coverElement_bijective f (op ⟨y⟩) p).2 z
    refine ⟨z', (hcover (op ⟨y⟩) p z').mp hz, b, ?_⟩
    have h₁ := coverChainComponent_element f K (chainMapVertex f K φ) (op ⟨y⟩) p z'
    refine h₁.symm.trans (congrArg Karoubi.Hom.f (hb.trans (congrArg (c + ·) ?_)))
    exact hdL (op ⟨y⟩) p b
  · intro y p z hz b hb
    have h₁ : ((coverChainComponent f K (chainMapVertex f K φ) p).app (op ⟨y⟩)).hom
        (coverElement f (op ⟨y⟩) p z) = (((naturalModule K).d (p+1) p).app (op ⟨y⟩)).hom b := by
      rw [hdL]
      refine Karoubi.hom_ext _ _ ?_
      exact (coverChainComponent_element f K _ (op ⟨y⟩) p z).trans hb
    obtain ⟨w, hw⟩ := (hq (op ⟨y⟩)).2 p (coverElement f (op ⟨y⟩) p z)
      ((hcover (op ⟨y⟩) p z).mpr hz) b h₁
    obtain ⟨w', rfl⟩ := (coverElement_bijective f (op ⟨y⟩) (p+1)).2 w
    refine ⟨w', (coverElement_bijective f (op ⟨y⟩) p).1 ?_⟩
    rw [← coverChains_d_element]
    exact hw

end Vertex

end Novikov
