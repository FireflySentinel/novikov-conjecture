module

public import Novikov.ThomChainModel
public import Novikov.GaussMapSignature
public import Novikov.CupGradedCommutative

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex Opposite OAI.Topology.SingularHomology
open scoped Simplicial

namespace Novikov

def singularCochain (X : TopCat.{0}) (n : ℕ) (ψ : rationalCocycle X n) : C(Simplex n, X) → ℚ :=
  fun σ => simplicialCochainValues (TopCat.toSSet.obj X) n ψ.1
    ((integralSingularSimplexEquiv X n).symm σ)

theorem rationalCohomologyClass_eval_oai (X : TopCat.{0}) (n : ℕ) (ψ : rationalCocycle X n)
    (e : Chains ℚ X n) (he : e ∈ (singularComplex ℚ X).cycles n) :
    rationalCohomologyClass X n ψ
        ((rationalOAIEquiv X n).symm ((singularComplex ℚ X).cycleClass e he)) =
      Finsupp.linearCombination ℚ (singularCochain X n ψ) e := by
  let zo := (oaiIntegralCyclesEquiv (singularComplex ℚ X) n).symm ⟨e, he⟩
  let F := HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} ℚ) (ComplexShape.down ℕ)
    (n+1) n (n-1)
  let b := shortComplexCycleMap (F.map (rationalSingularOAI_iso X).inv) zo
  have hb : b.1 = (rationalSingularOAIEquiv X n).symm e := by
    change (rationalSingularOAIEquiv X n).symm
      (oaiIntegralCyclesEquiv (singularComplex ℚ X) n zo).val = _
    rw [LinearEquiv.apply_symm_apply]
  have hcl : rationalOAIEquiv X n ((freeSingularHomologyIso X n).hom (chainClass _ n b)) =
      (singularComplex ℚ X).cycleClass e he := by
    have h₁ : homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj X) ≪≫
          rationalSingularOAI_iso X).hom n
            ((freeSingularHomologyIso X n).hom (chainClass _ n b)) =
        homologyMap (rationalSingularOAI_iso X).hom n (chainClass _ n b) := by
      rw [Iso.trans_hom, homologyMap_comp]
      refine congrArg (homologyMap (rationalSingularOAI_iso X).hom n) ?_
      exact ConcreteCategory.congr_hom ((homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ)
        n).mapIso (simpChainFreeComplexIso (TopCat.toSSet.obj X))).inv_hom_id (chainClass _ n b)
    have h₂ : shortComplexCycleMap (F.map (rationalSingularOAI_iso X).hom) b = zo := by
      apply Subtype.ext
      change rationalSingularOAIEquiv X n b.1 = zo.1
      rw [hb, LinearEquiv.apply_symm_apply]
      rfl
    have h₃ := (chainClass_natural (rationalSingularOAI_iso X).hom n b).trans
      (congrArg (chainClass _ n) h₂)
    refine (congrArg (oaiIntegralHomologyEquiv (singularComplex ℚ X) n) (h₁.trans h₃)).trans ?_
    refine (oaiIntegralHomologyEquiv_class _ n zo).trans ?_
    refine congrArg ((singularComplex ℚ X).quotientMap n) (Subtype.ext ?_)
    exact congrArg Subtype.val
      ((oaiIntegralCyclesEquiv (singularComplex ℚ X) n).apply_symm_apply ⟨e, he⟩)
  rw [← hcl, LinearEquiv.symm_apply_apply, rationalCohomologyClass_eval_freeClass]
  refine (simplicialFreeEval_of_values (TopCat.toSSet.obj X) n ψ.1 b.1).symm.trans ?_
  refine (congrArg (simplicialFreeEval (simplicialCochainValues (TopCat.toSSet.obj X) n ψ.1))
    hb).trans ?_
  clear hcl hb he zo b
  induction e using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single σ a =>
    rw [Finsupp.linearCombination_single]
    change simplicialFreeEval _ ((Finsupp.domLCongr (integralSingularSimplexEquiv X n)).symm
      (Finsupp.single σ a)) = a * _
    rw [Finsupp.domLCongr_symm, Finsupp.domLCongr_single, simplicialFreeEval_single]
    rfl

theorem integralSingularSimplexEquiv_map (X : TopCat.{0}) (l n : ℕ)
    (g : SimplexCategory.mk l ⟶ SimplexCategory.mk n) (F : C(Simplex l, Simplex n))
    (hF : ∀ t, F t = OAI.Analysis.FunctionSimplex.stdSimplex.map g.toOrderHom t)
    (x : (TopCat.toSSet.obj X) _⦋n⦌) :
    integralSingularSimplexEquiv X l ((TopCat.toSSet.obj X).map g.op x) =
      (integralSingularSimplexEquiv X n x).comp F := by
  have hh : ∀ u : Convexity.StdSimplex ℝ (Fin (l+1)),
      singularFunctionSimplexHomeomorph n (Convexity.StdSimplex.map g.toOrderHom u) =
        F (singularFunctionSimplexHomeomorph l u) := by
    intro u
    rw [hF]
    apply Subtype.ext
    funext j
    change (Convexity.StdSimplex.map g.toOrderHom u).weights j =
      FunOnFinite.linearMap ℝ ℝ g.toOrderHom u.weights j
    rw [Convexity.StdSimplex.weights_map, Finsupp.mapDomain_apply,
      Finsupp.sum_fintype _ _ (by simp), FunOnFinite.linearMap_apply_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite]
    simp [eq_comm]
  apply ContinuousMap.ext
  intro t
  obtain ⟨u, rfl⟩ := (singularFunctionSimplexHomeomorph l).surjective t
  change X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).map g.op x)
      ((singularFunctionSimplexHomeomorph l).symm (singularFunctionSimplexHomeomorph l u)) =
    X.toSSetObjEquiv _ x ((singularFunctionSimplexHomeomorph n).symm
      (F (singularFunctionSimplexHomeomorph l u)))
  rw [← hh, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  rfl

theorem integralSingularSimplexEquiv_symm_face (X : TopCat.{0}) (l n : ℕ)
    (g : SimplexCategory.mk l ⟶ SimplexCategory.mk n) (F : ⦋l⦌ₛ ⟶ ⦋n⦌ₛ)
    (h : ∀ t, simplexFace F t = OAI.Analysis.FunctionSimplex.stdSimplex.map g.toOrderHom t)
    (σ : C(Simplex n, X)) :
    (TopCat.toSSet.obj X).map g.op ((integralSingularSimplexEquiv X n).symm σ) =
      (integralSingularSimplexEquiv X l).symm (singularAct F σ) := by
  apply (integralSingularSimplexEquiv X l).injective
  rw [integralSingularSimplexEquiv_map X l n g (simplexFace F) h,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

theorem singularCochain_cup (X : TopCat.{0}) (p q r : ℕ) (h : p+q = r) (a : rationalCocycle X p)
    (b : rationalCocycle X q) (σ : C(Simplex r, X)) :
    singularCochain X r (rationalCupCocyclesAt X p q r h a b) σ =
      singularCochain X p a (singularAct (slantFront (show p ≤ r by omega)) σ) *
        singularCochain X q b (singularAct (slantBack (show q + p = r by omega)) σ) := by
  change simplicialCochainValues (TopCat.toSSet.obj X) r
    (simplicialCochainOfValues (TopCat.toSSet.obj X) r _) _ = _
  rw [simplicialCochainValues_ofValues]
  unfold singularCochain simplexRestriction
  rw [integralSingularSimplexEquiv_symm_face X p r _ (slantFront (show p ≤ r by omega)),
    integralSingularSimplexEquiv_symm_face X q r _ (slantBack (show q + p = r by omega))]
  · intro t
    refine congrArg (fun f => OAI.Analysis.FunctionSimplex.stdSimplex.map f t) (funext fun i => ?_)
    refine Fin.ext ?_
    change (i:ℕ) + p = p + i
    omega
  · intro t
    refine congrArg (fun f => OAI.Analysis.FunctionSimplex.stdSimplex.map f t) (funext fun i => ?_)
    refine Fin.ext ?_
    change (i:ℕ) = 0 + i
    omega

theorem singularCochain_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (a : rationalCocycle Y n)
    (σ : C(Simplex n, X)) :
    singularCochain X n (rationalCocyclePullback f n a) σ =
      singularCochain Y n a (f.hom.comp σ) := by
  change simplicialCochainValues (TopCat.toSSet.obj X) n ((rationalCochainPullback f).f n a.1) _ = _
  rw [simplicialCochainValues_pullback]
  refine congrArg (simplicialCochainValues (TopCat.toSSet.obj Y) n a.1) ?_
  apply (integralSingularSimplexEquiv Y n).injective
  rw [integralSingularSimplexEquiv_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem singularCochain_cocycle (X : TopCat.{0}) (m : ℕ) (a : rationalCocycle X m)
    (s : C(Simplex (m+1), X)) :
    ∑ i ∈ Finset.range (m+2), (-1:ℚ)^i * singularCochain X m a (singularAct (skipFace m i) s) =
      0 := by
  have hc : (rationalCochainComplex X).d m (m+1) a.1 = 0 := LinearMap.mem_ker.mp a.2
  have h := simplicialCochainValues_coboundary (TopCat.toSSet.obj X) m a.1
  change simplicialCochainValues (TopCat.toSSet.obj X) (m+1)
    ((rationalCochainComplex X).d m (m+1) a.1) = _ at h
  rw [hc] at h
  have e := congrFun h ((integralSingularSimplexEquiv X (m+1)).symm s)
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => (-1:ℚ)^i * singularCochain X m a (singularAct (skipFace m i) s))]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e.symm
  refine congrArg _ (congrArg (simplicialCochainValues (TopCat.toSSet.obj X) m a.1) ?_)
  apply (integralSingularSimplexEquiv X m).injective
  rw [Equiv.apply_symm_apply, singularAct_skipFace]
  refine Eq.trans ?_ (integralSingularSimplexEquiv_face X m i _).symm
  rw [Equiv.apply_symm_apply]

section Pairing

variable (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y]

def slantCochain (m : ℕ) (L : rationalCohomology (TopCat.of B) m) : C(Simplex m, B) → ℚ :=
  singularCochain (TopCat.of B) m (rationalCohomologyRepresentative (TopCat.of B) m L)

theorem slantCochain_cocycle (m : ℕ) (L : rationalCohomology (TopCat.of B) m)
    (s : C(Simplex (m+1), B)) :
    ∑ i ∈ Finset.range (m+2), (-1:ℚ)^i * slantCochain B m L (singularAct (skipFace m i) s) = 0 :=
  singularCochain_cocycle (TopCat.of B) m (rationalCohomologyRepresentative (TopCat.of B) m L) s

def slantCycle (m p d : ℕ) (h : p+m = d) (L : rationalCohomology (TopCat.of B) m) :
    Chains ℚ (B × Y) d →ₗ[ℚ] Chains ℚ Y p :=
  (singularChainsEquiv Y p).toLinearMap.comp
    ((slantN m (slantCochain B m L) Y d p h).hom.comp (singularChainsEquiv (B × Y) d).symm.toLinearMap)

theorem slantCycle_generator (m p d : ℕ) (h : p+m = d) (L : rationalCohomology (TopCat.of B) m)
    (τ : C(Simplex d, B × Y)) :
    slantCycle B Y m p d h L (Chains.generator τ) =
      slantCochain B m L (singularAct (slantFront (show m ≤ d by omega))
          (ContinuousMap.fst.comp τ)) •
        (Chains.generator (singularAct (slantBack h) (ContinuousMap.snd.comp τ)) :
          Chains ℚ Y p) := by
  have e : (singularChainsEquiv (B × Y) d).symm (Chains.generator τ) = singularBasis d τ := by
    rw [LinearEquiv.symm_apply_eq, singularChainsEquiv_basis]
  change singularChainsEquiv Y p (slantN m (slantCochain B m L) Y d p h
    ((singularChainsEquiv (B × Y) d).symm (Chains.generator τ))) = _
  rw [e, slantN_basis, map_smul, singularChainsEquiv_basis]

theorem cup_eval_eq_slant (m p d : ℕ) (h : p+m = d) (y : rationalCohomology (TopCat.of Y) p)
    (L : rationalCohomology (TopCat.of B) m) (c : Chains ℚ (B × Y) d)
    (hc : c ∈ (singularComplex ℚ (B × Y)).cycles d)
    (hs : slantCycle B Y m p d h L c ∈ (singularComplex ℚ Y).cycles p) :
    rationalCupProduct (TopCat.of (B × Y)) m p d (by omega)
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(B × Y, B))) m L)
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(B × Y, Y))) p y)
        ((rationalOAIEquiv (TopCat.of (B × Y)) d).symm
          ((singularComplex ℚ (B × Y)).cycleClass c hc)) =
      y ((rationalOAIEquiv (TopCat.of Y) p).symm
        ((singularComplex ℚ Y).cycleClass (slantCycle B Y m p d h L c) hs)) := by
  let prY : TopCat.of (B × Y) ⟶ TopCat.of Y :=
    TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(B × Y, Y))
  let prB : TopCat.of (B × Y) ⟶ TopCat.of B :=
    TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(B × Y, B))
  let a := rationalCohomologyRepresentative (TopCat.of Y) p y
  let l := rationalCohomologyRepresentative (TopCat.of B) m L
  have ha : rationalCohomologyClass (TopCat.of Y) p a = y :=
    rationalCohomologyClass_representative _ _ _
  have hl : rationalCohomologyClass (TopCat.of B) m l = L :=
    rationalCohomologyClass_representative _ _ _
  have e₁ : rationalCohomologyMap prY p y = rationalCohomologyClass (TopCat.of (B × Y)) p
      (rationalCocyclePullback prY p a) := by
    rw [rationalCohomologyClass_pullback, ha]
  have e₂ : rationalCohomologyMap prB m L = rationalCohomologyClass (TopCat.of (B × Y)) m
      (rationalCocyclePullback prB m l) := by
    rw [rationalCohomologyClass_pullback, hl]
  change rationalCupProduct (TopCat.of (B × Y)) m p d _ (rationalCohomologyMap prB m L)
    (rationalCohomologyMap prY p y) _ = _
  rw [e₁, e₂, rationalCupProduct_classes, rationalCohomologyClass_eval_oai]
  conv_rhs => rw [← ha]
  rw [rationalCohomologyClass_eval_oai]
  change _ = ((Finsupp.linearCombination ℚ (singularCochain (TopCat.of Y) p a)).comp
    (slantCycle B Y m p d h L)) c
  refine LinearMap.congr_fun (Finsupp.lhom_ext' fun τ => LinearMap.ext_ring ?_) c
  change Finsupp.linearCombination ℚ _ (Chains.generator τ : Chains ℚ (B × Y) d) =
    Finsupp.linearCombination ℚ _ (slantCycle B Y m p d h L (Chains.generator τ))
  rw [slantCycle_generator, map_smul]
  unfold Chains.generator
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
    singularCochain_cup, singularCochain_pullback, singularCochain_pullback, smul_eq_mul]
  rfl

theorem cup_eval_eq_of_slant_eq (m p d : ℕ) (hm : Even m) (h : p+m = d) (y : rationalCohomology (TopCat.of Y) p)
    (L : rationalCohomology (TopCat.of B) m) (c c' : Chains ℚ (B × Y) d)
    (hc : c ∈ (singularComplex ℚ (B × Y)).cycles d)
    (hc' : c' ∈ (singularComplex ℚ (B × Y)).cycles d)
    (z z' : (shiftedSingular 0 (B × Y)).cycles (d:ℤ))
    (hz : singularShiftedEquiv 0 (B × Y) d (d:ℤ) (sub_zero _)
      ((shiftedSingular 0 (B × Y)).iCycles (d:ℤ) z) = c)
    (hz' : singularShiftedEquiv 0 (B × Y) d (d:ℤ) (sub_zero _)
      ((shiftedSingular 0 (B × Y)).iCycles (d:ℤ) z') = c')
    (hs : homologyMap (slant m (slantCochain B m L) 0 (slantCochain_cocycle B m L) Y) (d:ℤ)
        ((shiftedSingular 0 (B × Y)).homologyπ (d:ℤ) z) =
      homologyMap (slant m (slantCochain B m L) 0 (slantCochain_cocycle B m L) Y) (d:ℤ)
        ((shiftedSingular 0 (B × Y)).homologyπ (d:ℤ) z')) :
    rationalCupProduct (TopCat.of (B × Y)) p m d h
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(B × Y, Y))) p y)
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(B × Y, B))) m L)
        ((rationalOAIEquiv (TopCat.of (B × Y)) d).symm
          ((singularComplex ℚ (B × Y)).cycleClass c hc)) =
      rationalCupProduct (TopCat.of (B × Y)) p m d h
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(B × Y, Y))) p y)
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(B × Y, B))) m L)
        ((rationalOAIEquiv (TopCat.of (B × Y)) d).symm
          ((singularComplex ℚ (B × Y)).cycleClass c' hc')) := by
  let l := slantCochain B m L
  let S := slant m l 0 (slantCochain_cocycle B m L) Y
  let K := shiftDown m (shiftedSingular 0 Y)
  have hp : (p:ℤ) - 0 = (d:ℤ) - m := by omega
  have hp1 : (((p+1 : ℕ)) : ℤ) - 0 = (d:ℤ) + 1 - m := by push_cast; omega
  have hK (i j : ℤ) : K.d i j = (shiftedSingular 0 Y).d (i - m) (j - m) := by
    change (-1:ℚ)^m • (shiftedSingular 0 Y).d (i - m) (j - m) = _
    rw [hm.neg_one_pow, one_smul]
  have image (w : (shiftedSingular 0 (B × Y)).cycles (d:ℤ)) (e : Chains ℚ (B × Y) d)
      (hw : singularShiftedEquiv 0 (B × Y) d (d:ℤ) (sub_zero _)
        ((shiftedSingular 0 (B × Y)).iCycles (d:ℤ) w) = e) :
      singularShiftedEquiv 0 Y p ((d:ℤ) - m) hp (K.iCycles (d:ℤ) (cyclesMap S (d:ℤ) w)) =
        slantCycle B Y m p d h L e := by
    have e₁ : K.iCycles (d:ℤ) (cyclesMap S (d:ℤ) w) =
        S.f (d:ℤ) ((shiftedSingular 0 (B × Y)).iCycles (d:ℤ) w) :=
      ConcreteCategory.congr_hom (cyclesMap_i S (d:ℤ)) w
    rw [e₁, ← hw]
    have e₂ : S.f (d:ℤ) = slantAt m l 0 Y (d:ℤ) p hp := slantF_eq m l 0 Y (d:ℤ) p hp
    rw [e₂]
    subst h
    change singularChainsEquiv Y p ((shiftedIso 0 Y p _ hp).hom ((shiftedIso 0 Y p _ hp).inv
        (slantN m l Y (p+m) p rfl ((shiftedIso 0 (B × Y) (p+m) _ (sub_zero _)).hom
          ((shiftedSingular 0 (B × Y)).iCycles _ w))))) =
      singularChainsEquiv Y p (slantN m l Y (p+m) p rfl
        ((singularChainsEquiv (B × Y) (p+m)).symm (singularChainsEquiv (B × Y) (p+m)
          ((shiftedIso 0 (B × Y) (p+m) _ (sub_zero _)).hom
            ((shiftedSingular 0 (B × Y)).iCycles _ w)))))
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg (singularChainsEquiv Y p)
      (ConcreteCategory.congr_hom (shiftedIso 0 Y p _ hp).inv_hom_id _)
  have closed (w : (shiftedSingular 0 (B × Y)).cycles (d:ℤ)) (e : Chains ℚ (B × Y) d)
      (hw : singularShiftedEquiv 0 (B × Y) d (d:ℤ) (sub_zero _)
        ((shiftedSingular 0 (B × Y)).iCycles (d:ℤ) w) = e) :
      slantCycle B Y m p d h L e ∈ (singularComplex ℚ Y).cycles p := by
    cases p with
    | zero => exact trivial
    | succ n =>
      refine (Complex.mem_cycles_succ ..).mpr ?_
      have hn : (n:ℤ) - 0 = (d:ℤ) - 1 - m := by push_cast at hp; omega
      have c₀ : K.d (d:ℤ) ((d:ℤ) - 1) (K.iCycles (d:ℤ) (cyclesMap S (d:ℤ) w)) = 0 :=
        ConcreteCategory.congr_hom (K.iCycles_d (d:ℤ) ((d:ℤ) - 1)) (cyclesMap S (d:ℤ) w)
      have e₁ := singularShiftedEquiv_d 0 Y n ((d:ℤ) - m) ((d:ℤ) - 1 - m) hp hn
        (K.iCycles (d:ℤ) (cyclesMap S (d:ℤ) w))
      rw [hK] at c₀
      rw [image w e hw] at e₁
      exact e₁.symm.trans ((congrArg (singularShiftedEquiv 0 Y n _ hn) c₀).trans (map_zero _))
  have s := closed z c hz
  have s' := closed z' c' hz'
  have comm : rationalCupProduct (TopCat.of (B × Y)) p m d h
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(B × Y, Y))) p y)
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(B × Y, B))) m L) =
      rationalCupProduct (TopCat.of (B × Y)) m p d (by omega)
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(B × Y, B))) m L)
        (rationalCohomologyMap (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(B × Y, Y))) p y) := by
    rw [rationalCupProduct_gradedComm _ p m d h, (hm.mul_left p).neg_one_pow, one_smul]
  rw [comm, cup_eval_eq_slant B Y m p d h y L c hc s, cup_eval_eq_slant B Y m p d h y L c' hc' s']
  refine congrArg (fun t => y ((rationalOAIEquiv (TopCat.of Y) p).symm t)) ?_
  have hπ (w : (shiftedSingular 0 (B × Y)).cycles (d:ℤ)) :
      homologyMap S (d:ℤ) ((shiftedSingular 0 (B × Y)).homologyπ (d:ℤ) w) =
        K.homologyπ (d:ℤ) (cyclesMap S (d:ℤ) w) :=
    ConcreteCategory.congr_hom (homologyπ_naturality S (d:ℤ)) w
  have h0 : K.homologyπ (d:ℤ) (cyclesMap S (d:ℤ) z - cyclesMap S (d:ℤ) z') = 0 := by
    rw [map_sub, sub_eq_zero, ← hπ, ← hπ]
    exact hs
  obtain ⟨v, hv⟩ := (homologyClass_eq_zero_iff (d:ℤ) _).mp h0
  have e₁ := singularShiftedEquiv_d 0 Y p ((d:ℤ) + 1 - m) ((d:ℤ) - m) hp1 hp v
  have hv' : K.d ((d:ℤ) + 1) (d:ℤ) v =
      K.iCycles (d:ℤ) (cyclesMap S (d:ℤ) z) - K.iCycles (d:ℤ) (cyclesMap S (d:ℤ) z') :=
    hv.trans (map_sub (K.iCycles (d:ℤ)).hom _ _)
  have hv'' : (shiftedSingular 0 Y).d ((d:ℤ) + 1 - m) ((d:ℤ) - m) v =
      K.iCycles (d:ℤ) (cyclesMap S (d:ℤ) z) - K.iCycles (d:ℤ) (cyclesMap S (d:ℤ) z') :=
    (ConcreteCategory.congr_hom (hK ((d:ℤ) + 1) (d:ℤ)).symm v).trans hv'
  have e₂ : singularShiftedEquiv 0 Y p ((d:ℤ) - m) hp
        ((shiftedSingular 0 Y).d ((d:ℤ) + 1 - m) ((d:ℤ) - m) v) =
      slantCycle B Y m p d h L c - slantCycle B Y m p d h L c' := by
    rw [hv'']
    exact (map_sub (singularShiftedEquiv 0 Y p ((d:ℤ) - m) hp).toLinearMap _ _).trans
      (congrArg₂ (· - ·) (image z c hz) (image z' c' hz'))
  replace e₁ := e₂.symm.trans e₁
  refine sub_eq_zero.mp ?_
  have key : (singularComplex ℚ Y).cycleClass _ s - (singularComplex ℚ Y).cycleClass _ s' =
      (singularComplex ℚ Y).cycleClass _ (sub_mem s s') :=
    (map_sub ((singularComplex ℚ Y).quotientMap p) ⟨_, s⟩ ⟨_, s'⟩).symm
  rw [key]
  exact (Complex.cycleClass_eq_zero_iff _ _).mpr ⟨_, e₁.symm⟩

end Pairing

theorem homologyMap_thomChain_eq {r q : ℕ} (F : FiberClass r) (Y : Type) [TopologicalSpace Y]
    (d : ℕ) (c : Chains ℚ (OrientedPlane q (r+2) × Y) d)
    (hc : c ∈ (singularComplex ℚ (OrientedPlane q (r+2) × Y)).cycles d)
    (z : Chains ℚ (ThomSpace q (r+2) Y) (r+2+d))
    (hz : z ∈ (singularComplex ℚ (ThomSpace q (r+2) Y)).cycles (r+2+d))
    (he : F.thomEquiv q Y d ((singularComplex ℚ _).cycleClass c hc) =
      (singularComplex ℚ _).cycleClass z hz)
    (w : (shiftedSingular 0 (OrientedPlane q (r+2) × Y)).cycles (d:ℤ))
    (hw : singularShiftedEquiv 0 (OrientedPlane q (r+2) × Y) d (d:ℤ) (sub_zero _)
      ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).iCycles (d:ℤ) w) = c)
    (u : (shiftedSingular ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y)).cycles (d:ℤ))
    (hu : singularShiftedEquiv ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y) (r+2+d) (d:ℤ)
      (by push_cast; omega)
      ((shiftedSingular ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y)).iCycles (d:ℤ) u) = z) :
    homologyMap (ThomSpace.thomChain F) (d:ℤ)
        ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).homologyπ (d:ℤ) w) =
      homologyMap (ThomSpace.thomProjection (q:=q) (r:=r) (Y:=Y)) (d:ℤ)
        ((shiftedSingular ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y)).homologyπ (d:ℤ) u) := by
  let k : ℤ := ((r+2 : ℕ):ℤ)
  let R := ThomSpace.relativeComplex q r Y
  let Q := oaiShifted k R
  have hn : (((r+2+d : ℕ)) : ℤ) - k = (d:ℤ) := by simp only [k]; push_cast; omega
  have hn1 : (((r+2+d+1 : ℕ)) : ℤ) - k = (d:ℤ) + 1 := by simp only [k]; push_cast; omega
  obtain ⟨hl, e⟩ := ThomSpace.thomChainLevel_class (q:=q) (Y:=Y) F d c hc
  have eA : FiberClass.thomExcision (r:=r) q Y (r+2+d) (F.thomRelative ContinuousMap.fst d
        ((singularComplex ℚ _).cycleClass c hc)) =
      FiberClass.thomAbsolute (r:=r) q Y d ((singularComplex ℚ _).cycleClass z hz) := by
    rw [← he]
    exact ((FiberClass.thomAbsolute (r:=r) q Y d).apply_symm_apply _).symm
  have hz' : (ThomSpace.relativeProjection q r Y).f (r+2+d) z ∈ R.cycles (r+2+d) :=
    (ThomSpace.relativeProjection q r Y).maps_cycles hz
  have eB : FiberClass.thomAbsolute (r:=r) q Y d ((singularComplex ℚ _).cycleClass z hz) =
      R.cycleClass _ hz' :=
    (ThomSpace.relativeProjection q r Y).homologyMap_cycleClass hz
  have eC : R.cycleClass _ hl = R.cycleClass _ hz' := e.symm.trans (eA.trans eB)
  have hb : ThomSpace.thomChainLevel F d c - (ThomSpace.relativeProjection q r Y).f (r+2+d) z ∈
      R.boundaries (r+2+d) := by
    refine (Complex.cycleClass_eq_zero_iff _ (sub_mem hl hz')).mp ?_
    exact (map_sub (R.quotientMap (r+2+d)) ⟨_, hl⟩ ⟨_, hz'⟩).trans (sub_eq_zero.mpr eC)
  obtain ⟨b, hb⟩ := hb
  have nat {K L : ChainComplex (ModuleCat.{1} ℚ) ℤ} (f : K ⟶ L) (y : K.cycles (d:ℤ)) :
      homologyMap f (d:ℤ) (K.homologyπ (d:ℤ) y) = L.homologyπ (d:ℤ) (cyclesMap f (d:ℤ) y) :=
    ConcreteCategory.congr_hom (homologyπ_naturality f (d:ℤ)) y
  have cyc {K L : ChainComplex (ModuleCat.{1} ℚ) ℤ} (f : K ⟶ L) (y : K.cycles (d:ℤ)) :
      L.iCycles (d:ℤ) (cyclesMap f (d:ℤ) y) = f.f (d:ℤ) (K.iCycles (d:ℤ) y) :=
    ConcreteCategory.congr_hom (cyclesMap_i f (d:ℤ)) y
  rw [nat, nat]
  refine sub_eq_zero.mp ((map_sub (Q.homologyπ (d:ℤ)).hom _ _).symm.trans ?_)
  refine (homologyClass_eq_zero_iff (d:ℤ) _).mpr ⟨(oaiEquiv k R (r+2+d+1) _ hn1).symm b, ?_⟩
  refine Eq.trans ?_ (map_sub (Q.iCycles (d:ℤ)).hom _ _).symm
  change _ = Q.iCycles (d:ℤ) (cyclesMap (ThomSpace.thomChain F) (d:ℤ) w) -
    Q.iCycles (d:ℤ) (cyclesMap (ThomSpace.thomProjection (q:=q) (r:=r)) (d:ℤ) u)
  rw [cyc, cyc]
  apply (oaiEquiv k R (r+2+d) (d:ℤ) hn).injective
  refine (oaiEquiv_d k R (r+2+d) _ _ hn1 hn _).trans ?_
  rw [LinearEquiv.apply_symm_apply, map_sub,
    ThomSpace.thomChain_apply F d (d:ℤ) (sub_zero _) hn,
    ThomSpace.thomProjection_apply (r+2+d) (d:ℤ) hn, hw, hu]
  exact hb

end Novikov
