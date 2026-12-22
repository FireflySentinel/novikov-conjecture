module

public import Novikov.CarriedChains
public import Novikov.RealizationHomology
public import OAI.AlgebraicGeometry.CycleClass.Geometric.LocalExcision
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set Topology Convexity HomologicalComplex
open scoped Simplicial unitInterval

namespace Novikov.RealizationComparison

open OAI.AlgebraicGeometry.CycleClass.Geometric

abbrev chainFunctor : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

abbrev realizationUnit (S : SSet.{0}) : S ⟶ TopCat.toSSet.obj (SSet.toTop.obj S) :=
  sSetTopAdj.unit.app S

abbrev singularMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    chainFunctor.obj (TopCat.toSSet.obj X) ⟶ chainFunctor.obj (TopCat.toSSet.obj Y) :=
  chainFunctor.map (TopCat.toSSet.map f)

def Comparison (S : SSet.{0}) : Prop := QuasiIso (chainFunctor.map (realizationUnit S))

theorem comparison_square {S T : SSet.{0}} (f : S ⟶ T) :
    chainFunctor.map f ≫ chainFunctor.map (realizationUnit T) =
      chainFunctor.map (realizationUnit S) ≫ singularMap (SSet.toTop.map f) := by
  have h : f ≫ realizationUnit T = realizationUnit S ≫ TopCat.toSSet.map (SSet.toTop.map f) :=
    sSetTopAdj.unit.naturality f
  exact (chainFunctor.map_comp _ _).symm.trans ((congrArg chainFunctor.map h).trans
    (chainFunctor.map_comp _ _))

theorem homologyπ_eq_zero_iff {R : Type} [Ring R] (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (x : C.cycles n) : C.homologyπ n x = 0 ↔ ∃ y : C.X (n+1), C.d (n+1) n y = C.iCycles n x := by
  have hex : (ShortComplex.mk (C.toCycles (n+1) n) (C.homologyπ n)
      (C.toCycles_comp_homologyπ (n+1) n)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (n+1) n (by simp))
  rw [ShortComplex.moduleCat_exact_iff] at hex
  have hi (y : C.X (n+1)) : C.iCycles n (C.toCycles (n+1) n y) = C.d (n+1) n y :=
    ConcreteCategory.congr_hom (C.toCycles_i (n+1) n) y
  constructor
  · intro h
    obtain ⟨y,hy⟩ := hex x h
    exact ⟨y,(hi y).symm.trans (congrArg (C.iCycles n) hy)⟩
  · rintro ⟨y,hy⟩
    have h : C.toCycles (n+1) n y = x :=
      (ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance ((hi y).trans hy)
    rw [←h]
    exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (n+1) n) y

def IsCycle {R : Type} [Ring R] (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (z : C.X n) : Prop :=
  C.d n ((ComplexShape.down ℕ).next n) z = 0

theorem isCycle_iCycles {R : Type} [Ring R] (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (x : C.cycles n) : IsCycle C n (C.iCycles n x) :=
  ConcreteCategory.congr_hom (C.iCycles_d n ((ComplexShape.down ℕ).next n)) x

theorem quasiIso_iff_cycles {R : Type} [Ring R] {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) :
    QuasiIso f ↔ ∀ n,
      (∀ z, IsCycle D n z → ∃ w, IsCycle C n w ∧ ∃ b, D.d (n+1) n b = z - f.f n w) ∧
      (∀ w, IsCycle C n w → (∃ b, D.d (n+1) n b = f.f n w) → ∃ a, C.d (n+1) n a = w) := by
  have hmk (E : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (z : E.X n) (hz : IsCycle E n z) :
      ∃ x : E.cycles n, E.iCycles n x = z :=
    ⟨E.cyclesMk z _ rfl hz,E.i_cyclesMk z _ rfl hz⟩
  have hi (n : ℕ) (x : C.cycles n) : D.iCycles n (cyclesMap f n x) = f.f n (C.iCycles n x) :=
    ConcreteCategory.congr_hom (cyclesMap_i f n) x
  have hπ (n : ℕ) (x : C.cycles n) :
      homologyMap f n (C.homologyπ n x) = D.homologyπ n (cyclesMap f n x) :=
    ConcreteCategory.congr_hom (homologyπ_naturality f n) x
  have hs (E : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) : Function.Surjective (E.homologyπ n) :=
    (ModuleCat.epi_iff_surjective (E.homologyπ n)).mp inferInstance
  have key (n : ℕ) : QuasiIsoAt f n ↔ Function.Bijective (homologyMap f n) := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ConcreteCategory.isIso_iff_bijective _
  have eqn (n : ℕ) : Function.Bijective (homologyMap f n) ↔
      (∀ z, IsCycle D n z → ∃ w, IsCycle C n w ∧ ∃ b, D.d (n+1) n b = z - f.f n w) ∧
      (∀ w, IsCycle C n w → (∃ b, D.d (n+1) n b = f.f n w) → ∃ a, C.d (n+1) n a = w) := by
    constructor
    · rintro ⟨hinj,hsurj⟩
      refine ⟨fun z hz => ?_,fun w hw hb => ?_⟩
      · obtain ⟨y,hy⟩ := hmk D n z hz
        obtain ⟨h,hh⟩ := hsurj (D.homologyπ n y)
        obtain ⟨x,rfl⟩ := hs C n h
        rw [hπ] at hh
        have h0 : D.homologyπ n (y - cyclesMap f n x) = 0 := by rw [map_sub,hh,sub_self]
        obtain ⟨b,hb⟩ := (homologyπ_eq_zero_iff D n _).mp h0
        refine ⟨C.iCycles n x,isCycle_iCycles C n x,b,hb.trans ?_⟩
        rw [map_sub,hy,hi]
      · obtain ⟨x,hx⟩ := hmk C n w hw
        obtain ⟨b,hb⟩ := hb
        have h0 : D.homologyπ n (cyclesMap f n x) = 0 :=
          (homologyπ_eq_zero_iff D n _).mpr ⟨b,by rw [hi,hx]; exact hb⟩
        have h1 : C.homologyπ n x = 0 := hinj (by rw [hπ,h0,map_zero])
        obtain ⟨a,ha⟩ := (homologyπ_eq_zero_iff C n _).mp h1
        exact ⟨a,ha.trans hx⟩
    · rintro ⟨hsurj,hinj⟩
      refine ⟨?_,fun h => ?_⟩
      · refine (injective_iff_map_eq_zero (homologyMap f n).hom).mpr fun h hh => ?_
        obtain ⟨x,rfl⟩ := hs C n h
        change homologyMap f n (C.homologyπ n x) = 0 at hh
        rw [hπ] at hh
        obtain ⟨b,hb⟩ := (homologyπ_eq_zero_iff D n _).mp hh
        obtain ⟨a,ha⟩ := hinj _ (isCycle_iCycles C n x) ⟨b,hb.trans (hi n x)⟩
        exact (homologyπ_eq_zero_iff C n x).mpr ⟨a,ha⟩
      · obtain ⟨y,rfl⟩ := hs D n h
        obtain ⟨w,hw,b,hb⟩ := hsurj _ (isCycle_iCycles D n y)
        obtain ⟨x,hx⟩ := hmk C n w hw
        refine ⟨C.homologyπ n x,?_⟩
        rw [hπ]
        have h0 : D.homologyπ n (y - cyclesMap f n x) = 0 :=
          (homologyπ_eq_zero_iff D n _).mpr ⟨b,by rw [map_sub,hi,hx]; exact hb⟩
        rw [map_sub,sub_eq_zero] at h0
        exact h0.symm
  rw [_root_.quasiIso_iff]
  exact forall_congr' fun n => (key n).trans (eqn n)

theorem quasiIso_of_homotopyInverse {X Y : TopCat.{0}} (j : X ⟶ Y) (r : Y ⟶ X)
    (h₁ : ContinuousMap.Homotopic (j ≫ r).hom (ContinuousMap.id X))
    (h₂ : ContinuousMap.Homotopic (r ≫ j).hom (ContinuousMap.id Y)) : QuasiIso (singularMap j) := by
  rw [_root_.quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h {Z W : TopCat.{0}} (f g : Z ⟶ W) (hfg : ContinuousMap.Homotopic f.hom g.hom) :
      homologyMap (singularMap f) n = homologyMap (singularMap g) n := by
    obtain ⟨H⟩ := hfg
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := f) (g := g) H
      (ModuleCat.of ℤ ℤ) n
  have hid (Z : TopCat.{0}) : homologyMap (singularMap (𝟙 Z)) n = 𝟙 _ := by
    rw [show singularMap (𝟙 Z) = 𝟙 _ by simp [singularMap],homologyMap_id]
  have hc {Z W V : TopCat.{0}} (f : Z ⟶ W) (g : W ⟶ V) :
      homologyMap (singularMap (f ≫ g)) n =
        homologyMap (singularMap f) n ≫ homologyMap (singularMap g) n := by
    rw [←homologyMap_comp]
    congr 1
    simp [singularMap]
  refine ⟨homologyMap (singularMap r) n,?_,?_⟩
  · rw [←hc,h (j ≫ r) (𝟙 X) h₁,hid]
  · rw [←hc,h (r ≫ j) (𝟙 Y) h₂,hid]

theorem comparison_of_isIso_unit (S : SSet.{0}) (h : ∀ n, Function.Bijective ((realizationUnit S).app n)) :
    Comparison S := by
  have : ∀ n, IsIso ((realizationUnit S).app n) := fun n => (isIso_iff_bijective _).mpr (h n)
  have : IsIso (realizationUnit S) := NatIso.isIso_of_isIso_app _
  unfold Comparison
  infer_instance

theorem comparison_point : Comparison (Δ[0] : SSet.{0}) := by
  refine comparison_of_isIso_unit _ fun n => ?_
  have : Subsingleton ((Δ[0] : SSet.{0}).obj n) :=
    ⟨fun a b => SSet.stdSimplex.objEquiv.injective (Subsingleton.elim
      (α := n.unop ⟶ ⦋0⦌) _ _)⟩
  have : Subsingleton ((TopCat.toSSet.obj (SSet.toTop.obj (Δ[0] : SSet.{0}))).obj n) :=
    ⟨fun a b => (TopCat.toSSetObjEquiv _ n).injective
      (ContinuousMap.ext fun t => Subsingleton.elim _ _)⟩
  refine ⟨fun a b _ => Subsingleton.elim _ _,fun y => ?_⟩
  exact ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0),Subsingleton.elim _ _⟩

instance (n : SimplexCategory) : ContractibleSpace (StdSimplex ℝ (Fin (n.len+1))) := by
  let e : StdSimplex ℝ (Fin (n.len+1)) ≃ₜ
      Set.range (fun t : StdSimplex ℝ (Fin (n.len+1)) => (t.weights : Fin (n.len+1) → ℝ)) :=
    (Homeomorph.Set.univ _).symm.trans
      (((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.len+1))).homeomorphImage Set.univ).trans
        (Homeomorph.setCongr Set.image_univ))
  have hc : Convex ℝ (Set.range (fun t : StdSimplex ℝ (Fin (n.len+1)) =>
      (t.weights : Fin (n.len+1) → ℝ))) := by
    rw [StdSimplex.range_toFun_comp_weights]
    intro x hx y hy a b ha hb hab
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq] at hx hy ⊢
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
    change (∑ i : Fin (n.len+1), (a*x i+b*y i)) = 1
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hx.2,hy.2,mul_one,mul_one,hab]
  have : ContractibleSpace (Set.range (fun t : StdSimplex ℝ (Fin (n.len+1)) =>
      (t.weights : Fin (n.len+1) → ℝ))) := hc.contractibleSpace ⟨_,mem_range_self (StdSimplex.single 0)⟩
  exact e.contractibleSpace

theorem comparison_stdSimplex (d : ℕ) : Comparison (Δ[d] : SSet.{0}) := by
  let p : (Δ[d] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0)
  obtain ⟨v,⟨H⟩⟩ := Novikov.PontryaginDef.standardSimplex_contraction ⦋d⦌
  let q : (Δ[0] : SSet.{0}) ⟶ Δ[d] :=
    { app := fun m => TypeCat.ofHom fun _ =>
        (Δ[d] : SSet.{0}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op v
      naturality := fun m l g => by
        apply ConcreteCategory.hom_ext
        intro x
        exact ConcreteCategory.congr_hom
          ((Novikov.PontryaginDef.constantSimplicialMap (Δ[d] : SSet.{0}) v).naturality g)
          ((Δ[d] : SSet.{0}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op v) |>.trans rfl }
  have hpq : p ≫ q = Novikov.PontryaginDef.constantSimplicialMap (Δ[d] : SSet.{0}) v := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have hqp : q ≫ p = 𝟙 (Δ[0] : SSet.{0}) := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim (α := m.unop ⟶ ⦋0⦌) _ _)
  have hp : QuasiIso (chainFunctor.map p) := by
    rw [_root_.quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    refine ⟨homologyMap (chainFunctor.map q) n,?_,?_⟩
    · rw [←homologyMap_comp,←chainFunctor.map_comp,hpq]
      have h := SSet.Homotopy.congr_homologyMap H (ModuleCat.of ℤ ℤ) n
      change homologyMap (chainFunctor.map _) n = homologyMap (chainFunctor.map _) n at h
      rw [h,chainFunctor.map_id,homologyMap_id]
    · rw [←homologyMap_comp,←chainFunctor.map_comp,hqp,chainFunctor.map_id,homologyMap_id]
  let e := SimplexCategory.toTopHomeo ⦋d⦌
  have : ContractibleSpace (SSet.toTop.obj (Δ[d] : SSet.{0})) := e.contractibleSpace
  have hP : Unique (SSet.toTop.obj (Δ[0] : SSet.{0})) :=
    inferInstanceAs (Unique |(Δ[0] : SSet.{0})|)
  have htp : QuasiIso (singularMap (SSet.toTop.map p)) := by
    obtain ⟨x₀,hx₀⟩ := id_nullhomotopic (SSet.toTop.obj (Δ[d] : SSet.{0}))
    let j : SSet.toTop.obj (Δ[0] : SSet.{0}) ⟶ SSet.toTop.obj (Δ[d] : SSet.{0}) :=
      TopCat.ofHom (ContinuousMap.const _ x₀)
    refine quasiIso_of_homotopyInverse _ j ?_ ?_
    · have h : (SSet.toTop.map p ≫ j).hom = ContinuousMap.const _ x₀ := ContinuousMap.ext fun _ => rfl
      rw [h]
      exact hx₀.symm
    · have h : (j ≫ SSet.toTop.map p).hom = ContinuousMap.id _ :=
        ContinuousMap.ext fun _ => Subsingleton.elim _ _
      rw [h]
  have h0 : QuasiIso (chainFunctor.map (realizationUnit (Δ[0] : SSet.{0}))) := comparison_point
  have h1 : QuasiIso (chainFunctor.map (realizationUnit (Δ[d] : SSet.{0})) ≫
      singularMap (SSet.toTop.map p)) := by
    rw [←comparison_square]
    infer_instance
  exact quasiIso_of_comp_right _ (singularMap (SSet.toTop.map p))

theorem mono_chainFunctor_map {S T : SSet.{0}} (f : S ⟶ T) [Mono f] : Mono (chainFunctor.map f) := by
  classical
  refine HomologicalComplex.mono_of_mono_f _ fun n => ?_
  have hf : Function.Injective (f.app (op ⦋n⦌)) :=
    (mono_iff_injective _).mp (inferInstanceAs (Mono (f.app (op ⦋n⦌))))
  let r : (chainFunctor.obj T).X n ⟶ (chainFunctor.obj S).X n :=
    Sigma.desc fun y : T _⦋n⦌ =>
      if h : ∃ x : S _⦋n⦌, f.app _ x = y then S.ιChainComplex h.choose else 0
  have hr : (chainFunctor.map f).f n ≫ r = 𝟙 _ := by
    refine Sigma.hom_ext _ _ fun x => ?_
    change S.ιChainComplex x ≫ (SSet.chainComplexMap f (ModuleCat.of ℤ ℤ)).f n ≫ r =
      S.ιChainComplex x ≫ 𝟙 _
    rw [←Category.assoc,SSet.ι_chainComplexMap_f,Category.comp_id]
    have h : ∃ x' : S _⦋n⦌, f.app _ x' = f.app _ x := ⟨x,rfl⟩
    refine (Sigma.ι_comp_desc _ _).trans ?_
    rw [dite_eq_left h,hf h.choose_spec]
  exact (SplitMono.mk r hr).mono

theorem quasiIso_middle {S S' : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)} (φ : S ⟶ S')
    (hS : S.ShortExact) (hS' : S'.ShortExact) (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₂ := by
  have iso {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : C ⟶ D) (hf : QuasiIso f) (n : ℕ) :
      Function.Bijective (homologyMap f n) := by
    have : IsIso (homologyMap f n) := inferInstance
    exact ConcreteCategory.bijective_of_isIso _
  rw [_root_.quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have n₁ (m : ℕ) : homologyMap S.f m ≫ homologyMap φ.τ₂ m =
      homologyMap φ.τ₁ m ≫ homologyMap S'.f m := by
    rw [←homologyMap_comp,←homologyMap_comp,φ.comm₁₂]
  have n₂ (m : ℕ) : homologyMap S.g m ≫ homologyMap φ.τ₃ m =
      homologyMap φ.τ₂ m ≫ homologyMap S'.g m := by
    rw [←homologyMap_comp,←homologyMap_comp,φ.comm₂₃]
  have e₁ (x : S.X₁.homology n) :
      homologyMap φ.τ₂ n (homologyMap S.f n x) = homologyMap S'.f n (homologyMap φ.τ₁ n x) :=
    ConcreteCategory.congr_hom (n₁ n) x
  have e₂ (x : S.X₂.homology n) :
      homologyMap φ.τ₃ n (homologyMap S.g n x) = homologyMap S'.g n (homologyMap φ.τ₂ n x) :=
    ConcreteCategory.congr_hom (n₂ n) x
  have x₂ := (ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₂ n)
  have x₂' := (ShortComplex.moduleCat_exact_iff _).mp (hS'.homology_exact₂ n)
  have x₁ := (ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₁ (n+1) n (by simp))
  have x₁' := (ShortComplex.moduleCat_exact_iff _).mp (hS'.homology_exact₁ (n+1) n (by simp))
  have hδ (c : S.X₃.homology (n+1)) :
      homologyMap φ.τ₁ n (hS.δ (n+1) n (by simp) c) =
        hS'.δ (n+1) n (by simp) (homologyMap φ.τ₃ (n+1) c) :=
    ConcreteCategory.congr_hom (HomologicalComplex.HomologySequence.δ_naturality φ hS hS' (n+1) n (by simp)) c
  have zfg (m : ℕ) (x : S.X₁.homology m) : homologyMap S.g m (homologyMap S.f m x) = 0 := by
    have h : homologyMap S.f m ≫ homologyMap S.g m = 0 := by
      rw [←homologyMap_comp,S.zero,homologyMap_zero]
    exact ConcreteCategory.congr_hom h x
  have zfg' (m : ℕ) (x : S'.X₁.homology m) : homologyMap S'.g m (homologyMap S'.f m x) = 0 := by
    have h : homologyMap S'.f m ≫ homologyMap S'.g m = 0 := by
      rw [←homologyMap_comp,S'.zero,homologyMap_zero]
    exact ConcreteCategory.congr_hom h x
  have zδ (c : S.X₃.homology (n+1)) : homologyMap S.f n (hS.δ (n+1) n (by simp) c) = 0 :=
    ConcreteCategory.congr_hom (hS.δ_comp (n+1) n (by simp)) c
  have zδ' (c : S'.X₃.homology (n+1)) : homologyMap S'.f n (hS'.δ (n+1) n (by simp) c) = 0 :=
    ConcreteCategory.congr_hom (hS'.δ_comp (n+1) n (by simp)) c
  have inj : Function.Injective (homologyMap φ.τ₂ n) := by
    refine (injective_iff_map_eq_zero (homologyMap φ.τ₂ n).hom).mpr fun x hx => ?_
    change homologyMap φ.τ₂ n x = 0 at hx
    have hg : homologyMap S.g n x = 0 := (iso _ h₃ n).1 (by rw [e₂,hx,map_zero,map_zero])
    obtain ⟨a,ha⟩ := x₂ x hg
    change homologyMap S.f n a = x at ha
    have h0 : homologyMap S'.f n (homologyMap φ.τ₁ n a) = 0 := by rw [←e₁,ha,hx]
    obtain ⟨c',hc'⟩ := x₁' _ h0
    change hS'.δ (n+1) n (by simp) c' = homologyMap φ.τ₁ n a at hc'
    obtain ⟨c,rfl⟩ := (iso _ h₃ (n+1)).2 c'
    have ha' : hS.δ (n+1) n (by simp) c = a := (iso _ h₁ n).1 ((hδ c).trans hc')
    rw [←ha,←ha',zδ]
  have surj : Function.Surjective (homologyMap φ.τ₂ n) := by
    intro y
    obtain ⟨z,hz⟩ := (iso _ h₃ n).2 (homologyMap S'.g n y)
    have hzg : ∃ x, homologyMap S.g n x = z := by
      cases n with
      | zero =>
        have hs : Function.Surjective (S.g.f 0) := by
          have := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS 0
          exact this.moduleCat_surjective_g
        obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (S.X₃.homologyπ 0)).mp inferInstance z
        obtain ⟨x₀,hx₀⟩ := hs (S.X₃.iCycles 0 w)
        have hc : IsCycle S.X₂ 0 x₀ := by
          change S.X₂.d 0 _ x₀ = 0
          rw [S.X₂.shape 0 _ (by simp)]
          rfl
        refine ⟨S.X₂.homologyπ 0 (S.X₂.cyclesMk x₀ _ rfl hc),?_⟩
        have h1 : homologyMap S.g 0 (S.X₂.homologyπ 0 (S.X₂.cyclesMk x₀ _ rfl hc)) =
            S.X₃.homologyπ 0 (cyclesMap S.g 0 (S.X₂.cyclesMk x₀ _ rfl hc)) :=
          ConcreteCategory.congr_hom (homologyπ_naturality S.g 0) _
        rw [h1]
        congr 1
        refine (ModuleCat.mono_iff_injective (S.X₃.iCycles 0)).mp inferInstance ?_
        have h2 : S.X₃.iCycles 0 (cyclesMap S.g 0 (S.X₂.cyclesMk x₀ _ rfl hc)) =
            S.g.f 0 (S.X₂.iCycles 0 (S.X₂.cyclesMk x₀ _ rfl hc)) :=
          ConcreteCategory.congr_hom (cyclesMap_i S.g 0) _
        exact h2.trans ((congrArg (S.g.f 0) (S.X₂.i_cyclesMk x₀ _ rfl hc)).trans hx₀)
      | succ m =>
        have x₃ := (ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₃ (m+1) m (by simp))
        have hδ' : homologyMap φ.τ₁ m (hS.δ (m+1) m (by simp) z) =
            hS'.δ (m+1) m (by simp) (homologyMap φ.τ₃ (m+1) z) :=
          ConcreteCategory.congr_hom
            (HomologicalComplex.HomologySequence.δ_naturality φ hS hS' (m+1) m (by simp)) z
        have zg : hS'.δ (m+1) m (by simp) (homologyMap S'.g (m+1) y) = 0 :=
          ConcreteCategory.congr_hom (hS'.comp_δ (m+1) m (by simp)) y
        have h0 : hS.δ (m+1) m (by simp) z = 0 :=
          (iso _ h₁ m).1 (by rw [hδ',hz,zg,map_zero])
        exact x₃ z h0
    obtain ⟨x,hx⟩ := hzg
    have h0 : homologyMap S'.g n (y - homologyMap φ.τ₂ n x) = 0 := by
      rw [map_sub,←e₂,hx,hz,sub_self]
    obtain ⟨b,hb⟩ := x₂' _ h0
    change homologyMap S'.f n b = _ at hb
    obtain ⟨a,rfl⟩ := (iso _ h₁ n).2 b
    exact ⟨x + homologyMap S.f n a,by rw [map_add,e₁,hb]; abel⟩
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨inj,surj⟩

theorem quasiIso_relative {A B A' B' : ChainComplex (ModuleCat.{0} ℤ) ℕ} (i : A ⟶ B) (i' : A' ⟶ B')
    [Mono i] [Mono i'] (f : A ⟶ A') (g : B ⟶ B') (w : i ≫ g = f ≫ i') (hf : QuasiIso f)
    (hg : QuasiIso g) : QuasiIso (cokernel.map i i' f g w) := by
  let S : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
    ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  let S' : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
    ShortComplex.mk i' (cokernel.π i') (cokernel.condition i')
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have hS' : S'.ShortExact := { exact := ShortComplex.exact_cokernel i' }
  let φ : S ⟶ S' := ShortComplex.homMk f g (cokernel.map i i' f g w) w.symm
    (cokernel.π_desc _ _ _).symm
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS hS' hf hg

theorem quasiIso_total {A B A' B' : ChainComplex (ModuleCat.{0} ℤ) ℕ} (i : A ⟶ B) (i' : A' ⟶ B')
    [Mono i] [Mono i'] (f : A ⟶ A') (g : B ⟶ B') (w : i ≫ g = f ≫ i') (hf : QuasiIso f)
    (hr : QuasiIso (cokernel.map i i' f g w)) : QuasiIso g := by
  let S : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
    ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  let S' : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
    ShortComplex.mk i' (cokernel.π i') (cokernel.condition i')
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have hS' : S'.ShortExact := { exact := ShortComplex.exact_cokernel i' }
  let φ : S ⟶ S' := ShortComplex.homMk f g (cokernel.map i i' f g w) w.symm
    (cokernel.π_desc _ _ _).symm
  exact quasiIso_middle φ hS hS' hf hr

theorem mono_singularMap {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Function.Injective f) :
    Mono (singularMap f) := by
  have : Mono f := (TopCat.mono_iff_injective f).mpr hf
  have : (TopCat.toSSet.{0}).IsRightAdjoint := sSetTopAdj.isRightAdjoint
  have : Mono (TopCat.toSSet.map f) := inferInstance
  exact mono_chainFunctor_map _

theorem quasiIso_subspaceMap_relative {X Y : TopCat.{0}} (f : X ⟶ Y) {A : Set X} {B : Set Y}
    (h : MapsTo f A B) (hf : QuasiIso (singularMap f))
    (hA : QuasiIso (singularMap (LocalHomology.Cycles.subspaceMap f h))) :
    QuasiIso (LocalHomology.Cycles.relativeSingularChainsMap f h) := by
  have : Mono (singularMap (LocalHomology.Cycles.subspaceInclusion X A)) :=
    mono_singularMap _ Subtype.val_injective
  have : Mono (singularMap (LocalHomology.Cycles.subspaceInclusion Y B)) :=
    mono_singularMap _ Subtype.val_injective
  have w : singularMap (LocalHomology.Cycles.subspaceInclusion X A) ≫ singularMap f =
      singularMap (LocalHomology.Cycles.subspaceMap f h) ≫
        singularMap (LocalHomology.Cycles.subspaceInclusion Y B) := by
    have e : LocalHomology.Cycles.subspaceInclusion X A ≫ f =
        LocalHomology.Cycles.subspaceMap f h ≫ LocalHomology.Cycles.subspaceInclusion Y B := rfl
    simp only [singularMap,←Functor.map_comp,e]
  exact quasiIso_relative _ _ _ _ w hA hf

theorem quasiIso_relative_of_attach {B Y : TopCat.{0}} (f : B ⟶ Y) {A : Set B} {X : Set Y}
    (hAX : MapsTo f A X) (hX : IsClosed X) (hA : IsClosed A) (hpre : ∀ y, f y ∈ X → y ∈ A)
    (hopen : ∀ W : Set B, IsOpen W → W ⊆ Aᶜ → IsOpen (f '' W)) (hinj : InjOn f Aᶜ)
    (hsurj : Xᶜ ⊆ f '' Aᶜ)
    (hquot : IsQuotientMap (Sum.elim (Subtype.val : X → Y) f)) (b : B) (hb : b ∉ A)
    (hbc : IsClosed {b}) (hfbc : IsClosed {f b})
    (H : C(I × ({b}ᶜ : Set B), ({b}ᶜ : Set B))) (h0 : ∀ y : ({b}ᶜ : Set B), H (0,y) = y)
    (h1 : ∀ y : ({b}ᶜ : Set B), (H (1,y) : B) ∈ A)
    (hfix : ∀ (t : I) (y : ({b}ᶜ : Set B)), (y : B) ∈ A → H (t,y) = y) :
    QuasiIso (LocalHomology.Cycles.relativeSingularChainsMap f hAX) := by
  let U' : Set B := {b}ᶜ
  let U : Set Y := {f b}ᶜ
  have hfb : f b ∉ X := fun h => hb (hpre b h)
  have hAU : A ⊆ U' := fun y hy (h : y = b) => hb (h ▸ hy)
  have hXU : X ⊆ U := fun y hy (h : y = f b) => hfb (h ▸ hy)
  have hfU : MapsTo f U' U := by
    intro y hy (h : f y = f b)
    have hyA : y ∉ A := fun hyA => hfb (h ▸ hAX hyA)
    exact hy (hinj hyA hb h)
  have hU' : IsOpen U' := hbc.isOpen_compl
  have hU : IsOpen U := hfbc.isOpen_compl
  let q : X ⊕ U' → U := Sum.elim (fun x => ⟨x.1,hXU x.2⟩) (fun y => ⟨f y.1,hfU y.2⟩)
  have hqc : Continuous q :=
    continuous_sum_dom.mpr ⟨continuous_subtype_val.subtype_mk _,
      (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hq : IsQuotientMap q := by
    refine ⟨.of_isOpen_preimage_iff_isOpen fun W => ?_,fun u => ?_⟩
    · refine ⟨fun hW => ?_,fun hW => hW.preimage hqc⟩
      obtain ⟨h₁,h₂⟩ := isOpen_sum_iff.mp hW
      refine hU.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr ?_
      refine hquot.isOpen_preimage.mp (isOpen_sum_iff.mpr ⟨?_,?_⟩)
      · have e : Sum.inl ⁻¹' (Sum.elim (Subtype.val : X → Y) f ⁻¹' (Subtype.val '' W)) =
            Sum.inl ⁻¹' (q ⁻¹' W) := by
          ext x
          constructor
          · rintro ⟨u,hu,h⟩
            have e : u = q (Sum.inl x) := Subtype.ext h
            change q (Sum.inl x) ∈ W
            rw [←e]
            exact hu
          · exact fun hx => ⟨_,hx,rfl⟩
        rw [e]
        exact h₁
      · have e : Sum.inr ⁻¹' (Sum.elim (Subtype.val : X → Y) f ⁻¹' (Subtype.val '' W)) =
            Subtype.val '' (Sum.inr ⁻¹' (q ⁻¹' W)) := by
          ext y
          constructor
          · rintro ⟨u,hu,h⟩
            have hyb : y ∈ U' := fun hyb => u.2 (h.trans (congrArg f hyb))
            have e : u = q (Sum.inr ⟨y,hyb⟩) := Subtype.ext h
            refine ⟨⟨y,hyb⟩,?_,rfl⟩
            change q (Sum.inr ⟨y,hyb⟩) ∈ W
            rw [←e]
            exact hu
          · rintro ⟨z,hz,rfl⟩
            exact ⟨_,hz,rfl⟩
        rw [e]
        exact hU'.isOpenEmbedding_subtypeVal.isOpenMap _ h₂
    · by_cases h : (u : Y) ∈ X
      · exact ⟨Sum.inl ⟨u,h⟩,rfl⟩
      · obtain ⟨y,_,hy⟩ := hsurj h
        have hyb : y ∈ U' := fun hyb => u.2 (hy.symm.trans (congrArg f hyb))
        exact ⟨Sum.inr ⟨y,hyb⟩,Subtype.ext hy⟩
  let G : I × (X ⊕ U') → U := fun z =>
    Sum.elim (fun x => q (Sum.inl x)) (fun y => q (Sum.inr (H (z.1,y)))) z.2
  have hG : Continuous G := by
    have h : Continuous (fun z : (I × X) ⊕ (I × U') =>
        Sum.elim (fun w : I × X => q (Sum.inl w.2)) (fun w : I × U' => q (Sum.inr (H w))) z) :=
      continuous_sum_dom.mpr ⟨hqc.comp (continuous_inl.comp continuous_snd),
        hqc.comp (continuous_inr.comp H.continuous)⟩
    have e : G = (fun z : (I × X) ⊕ (I × U') =>
        Sum.elim (fun w : I × X => q (Sum.inl w.2)) (fun w : I × U' => q (Sum.inr (H w))) z) ∘
          Homeomorph.prodSumDistrib := by
      funext z
      rcases z with ⟨t,x | y⟩ <;> rfl
    rw [e]
    exact h.comp Homeomorph.prodSumDistrib.continuous
  have hwd (t : I) (z z' : X ⊕ U') (h : q z = q z') : G (t,z) = G (t,z') := by
    have hv := congrArg (Subtype.val : U → Y) h
    have key (x : X) (y : U') (h : (x : Y) = f y.1) : G (t,Sum.inl x) = G (t,Sum.inr y) := by
      have hy : (y : B) ∈ A := hpre _ (h ▸ x.2)
      change q (Sum.inl x) = q (Sum.inr (H (t,y)))
      rw [hfix t y hy]
      exact Subtype.ext h
    rcases z with x | y <;> rcases z' with x' | y'
    · exact h
    · exact key x y' hv
    · exact (key x' y hv.symm).symm
    · change f y.1 = f y'.1 at hv
      by_cases hy : (y : B) ∈ A
      · have hy' : (y' : B) ∈ A := hpre _ (hv ▸ hAX hy)
        change q (Sum.inr (H (t,y))) = q (Sum.inr (H (t,y')))
        rw [hfix t y hy,hfix t y' hy']
        exact h
      · have hy' : (y' : B) ∉ A := fun hy' => hy (hpre _ (hv ▸ hAX hy'))
        rw [show y = y' from Subtype.ext (hinj hy hy' hv)]
  let s : U → X ⊕ U' := Function.surjInv hq.surjective
  have hs (u : U) : q (s u) = u := Function.surjInv_eq hq.surjective u
  let K : I × U → U := fun z => G (z.1,s z.2)
  have hKq (t : I) (z : X ⊕ U') : K (t,q z) = G (t,z) := hwd t _ _ (hs _)
  have hK : Continuous K := by
    refine hq.continuous_lift_prod_right ?_
    have e : (fun p : I × (X ⊕ U') => K (p.1,q p.2)) = G := funext fun p => hKq p.1 p.2
    rw [e]
    exact hG
  have hK0 (u : U) : K (0,u) = u := by
    obtain ⟨z,rfl⟩ := hq.surjective u
    rw [hKq]
    rcases z with x | y
    · rfl
    · change q (Sum.inr (H (0,y))) = q (Sum.inr y)
      rw [h0]
  have hK1 (u : U) : (K (1,u) : Y) ∈ X := by
    obtain ⟨z,rfl⟩ := hq.surjective u
    rw [hKq]
    rcases z with x | y
    · exact x.2
    · exact hAX (h1 y)
  have hKX (t : I) (x : X) : K (t,⟨x.1,hXU x.2⟩) = ⟨x.1,hXU x.2⟩ := hKq t (Sum.inl x)
  let jA : TopCat.of A ⟶ TopCat.of U' := TopCat.ofHom ⟨fun a => ⟨a.1,hAU a.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  let rA : TopCat.of U' ⟶ TopCat.of A := TopCat.ofHom ⟨fun y => ⟨(H (1,y) : B),h1 y⟩,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let jX : TopCat.of X ⟶ TopCat.of U := TopCat.ofHom ⟨fun a => ⟨a.1,hXU a.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  let rX : TopCat.of U ⟶ TopCat.of X := TopCat.ofHom ⟨fun y => ⟨(K (1,y) : Y),hK1 y⟩,
    (continuous_subtype_val.comp (hK.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hjA : QuasiIso (singularMap jA) := by
    refine quasiIso_of_homotopyInverse jA rA ?_ ?_
    · have e : (jA ≫ rA).hom = ContinuousMap.id (TopCat.of A) :=
        ContinuousMap.ext fun a => Subtype.ext <|
          congrArg (Subtype.val : U' → B) (hfix 1 ⟨a.1,hAU a.2⟩ a.2)
      rw [e]
    · exact ⟨(show ContinuousMap.Homotopy (ContinuousMap.id (TopCat.of U')) (rA ≫ jA).hom from
        { toContinuousMap := H
          map_zero_left := h0
          map_one_left := fun _ => Subtype.ext rfl }).symm⟩
  have hjX : QuasiIso (singularMap jX) := by
    refine quasiIso_of_homotopyInverse jX rX ?_ ?_
    · have e : (jX ≫ rX).hom = ContinuousMap.id (TopCat.of X) :=
        ContinuousMap.ext fun a => Subtype.ext <| congrArg (Subtype.val : U → Y) (hKX 1 a)
      rw [e]
    · exact ⟨(show ContinuousMap.Homotopy (ContinuousMap.id (TopCat.of U)) (rX ≫ jX).hom from
        { toContinuousMap := ⟨K,hK⟩
          map_zero_left := hK0
          map_one_left := fun _ => Subtype.ext rfl }).symm⟩
  have hidB : MapsTo (𝟙 B : B ⟶ B) A U' := hAU
  have hidY : MapsTo (𝟙 Y : Y ⟶ Y) X U := hXU
  have h1B : QuasiIso (LocalHomology.Cycles.relativeSingularChainsMap (𝟙 B) hidB) := by
    refine quasiIso_subspaceMap_relative _ hidB ?_ ?_
    · rw [show singularMap (𝟙 B) = 𝟙 _ by simp [singularMap]]
      infer_instance
    · exact hjA
  have h1Y : QuasiIso (LocalHomology.Cycles.relativeSingularChainsMap (𝟙 Y) hidY) := by
    refine quasiIso_subspaceMap_relative _ hidY ?_ ?_
    · rw [show singularMap (𝟙 Y) = 𝟙 _ by simp [singularMap]]
      infer_instance
    · exact hjX
  have hcB : U'ᶜ ⊆ Aᶜ := fun y hy h => hy (hAU h)
  have hV' : IsOpen (Aᶜ : Set B) := hA.isOpen_compl
  have hcoverB : (Aᶜ : Set B) ∪ U' = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    by_cases h : y ∈ A
    · exact Or.inr (hAU h)
    · exact Or.inl h
  have hcoverY : (Xᶜ : Set Y) ∪ U = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    by_cases h : y ∈ X
    · exact Or.inr (hXU h)
    · exact Or.inl h
  have e3 := LocalExcision.Cycles.relativeCoverInclusion_quasiIso B Aᶜ U' hV' hU' hcoverB
  have e4 := LocalExcision.Cycles.relativeCoverInclusion_quasiIso Y Xᶜ U hX.isOpen_compl hU hcoverY
  have hfV : MapsTo f Aᶜ Xᶜ := fun y hy h => hy (hpre y h)
  let g : (Aᶜ : Set B) → (Xᶜ : Set Y) := fun y => ⟨f y.1,hfV y.2⟩
  have hg : IsHomeomorph g := by
    refine ⟨(f.hom.continuous.comp continuous_subtype_val).subtype_mk _,?_,?_,?_⟩
    · intro W hW
      have h := hopen (Subtype.val '' W) (hV'.isOpenEmbedding_subtypeVal.isOpenMap _ hW)
        (Subtype.coe_image_subset _ _)
      have e : g '' W = Subtype.val ⁻¹' (f '' (Subtype.val '' W)) := by
        ext z
        constructor
        · rintro ⟨y,hy,rfl⟩
          exact ⟨y.1,⟨y,hy,rfl⟩,rfl⟩
        · rintro ⟨y,⟨y',hy',rfl⟩,hz⟩
          exact ⟨y',hy',Subtype.ext hz⟩
      rw [e]
      exact h.preimage continuous_subtype_val
    · intro y y' h
      exact Subtype.ext (hinj y.2 y'.2 (congrArg Subtype.val h))
    · intro z
      obtain ⟨y,hy,h⟩ := hsurj z.2
      exact ⟨⟨y,hy⟩,Subtype.ext h⟩
  let e : (Aᶜ : Set B) ≃ₜ (Xᶜ : Set Y) := hg.homeomorph g
  have hmem (y : (Aᶜ : Set B)) :
      y ∈ (Subtype.val ⁻¹' U' : Set (Aᶜ : Set B)) ↔ e y ∈ (Subtype.val ⁻¹' U : Set (Xᶜ : Set Y)) := by
    constructor
    · exact fun h => hfU h
    · exact fun h (hyb : (y : B) = b) => h (congrArg f hyb)
  let φ₅ : TopCat.of (Aᶜ : Set B) ⟶ TopCat.of (Xᶜ : Set Y) :=
    (TopCat.isoOfHomeo (X := TopCat.of (Aᶜ : Set B)) (Y := TopCat.of (Xᶜ : Set Y)) e).hom
  have hm5 : MapsTo φ₅ (Subtype.val ⁻¹' U' : Set (Aᶜ : Set B))
      (Subtype.val ⁻¹' U : Set (Xᶜ : Set Y)) :=
    fun (y : (Aᶜ : Set B)) h => (hmem y).mp h
  let m5 := LocalHomology.Cycles.relativeSingularChainsMap φ₅ hm5
  have hhom {Z W : TopCat.{0}} (φ : Z ≃ₜ W) : QuasiIso (singularMap (TopCat.isoOfHomeo φ).hom) := by
    refine quasiIso_of_homotopyInverse _ (TopCat.isoOfHomeo φ).inv ?_ ?_
    · have e : ((TopCat.isoOfHomeo φ).hom ≫ (TopCat.isoOfHomeo φ).inv).hom = ContinuousMap.id Z := by
        rw [Iso.hom_inv_id]
        rfl
      rw [e]
    · have e : ((TopCat.isoOfHomeo φ).inv ≫ (TopCat.isoOfHomeo φ).hom).hom = ContinuousMap.id W := by
        rw [Iso.inv_hom_id]
        rfl
      rw [e]
  have h5 : QuasiIso m5 := by
    have hφ : QuasiIso (singularMap φ₅) :=
      hhom (Z := TopCat.of (Aᶜ : Set B)) (W := TopCat.of (Xᶜ : Set Y)) e
    refine quasiIso_subspaceMap_relative _ hm5 hφ ?_
    let eA : (Subtype.val ⁻¹' U' : Set (Aᶜ : Set B)) ≃ₜ (Subtype.val ⁻¹' U : Set (Xᶜ : Set Y)) :=
      e.subtype hmem
    have h : LocalHomology.Cycles.subspaceMap φ₅ hm5 =
        (TopCat.isoOfHomeo (X := TopCat.of (Subtype.val ⁻¹' U' : Set (Aᶜ : Set B)))
          (Y := TopCat.of (Subtype.val ⁻¹' U : Set (Xᶜ : Set Y))) eA).hom := by
      apply TopCat.hom_ext
      exact ContinuousMap.ext fun _ => rfl
    exact (congrArg (fun m => QuasiIso (singularMap m)) h).mpr
      (hhom (Z := TopCat.of (Subtype.val ⁻¹' U' : Set (Aᶜ : Set B)))
        (W := TopCat.of (Subtype.val ⁻¹' U : Set (Xᶜ : Set Y))) eA)
  have sq : m5 ≫ LocalExcision.Cycles.relativeCoverInclusion Y Xᶜ U =
      LocalExcision.Cycles.relativeCoverInclusion B Aᶜ U' ≫
        LocalHomology.Cycles.relativeSingularChainsMap f hfU := by
    apply (cancel_epi (LocalHomology.Cycles.relativeChainProjection _ _)).mp
    have c (Z W : TopCat.{0}) (φ : Z ⟶ W) (S : Set Z) (T : Set W) (h : MapsTo φ S T) :
        LocalHomology.Cycles.relativeChainProjection Z S ≫
          LocalHomology.Cycles.relativeSingularChainsMap φ h =
        singularMap φ ≫ LocalHomology.Cycles.relativeChainProjection W T :=
      cokernel.π_desc _ _ _
    have he : LocalHomology.Cycles.relativeChainProjection (TopCat.of (Aᶜ : Set B))
          (Subtype.val ⁻¹' U') ≫ m5 =
        singularMap φ₅ ≫
          LocalHomology.Cycles.relativeChainProjection (TopCat.of (Xᶜ : Set Y)) (Subtype.val ⁻¹' U) :=
      c (TopCat.of (Aᶜ : Set B)) (TopCat.of (Xᶜ : Set Y)) φ₅ _ _ hm5
    have h₁ := c (TopCat.of (Xᶜ : Set Y)) Y (LocalHomology.Cycles.subspaceInclusion Y Xᶜ)
      (Subtype.val ⁻¹' U) U (fun _ h => h)
    have h₂ := c (TopCat.of (Aᶜ : Set B)) B (LocalHomology.Cycles.subspaceInclusion B Aᶜ)
      (Subtype.val ⁻¹' U') U' (fun _ h => h)
    have h₃ := c B Y f U' U hfU
    have hsq : φ₅ ≫ LocalHomology.Cycles.subspaceInclusion Y Xᶜ =
        LocalHomology.Cycles.subspaceInclusion B Aᶜ ≫ f := rfl
    have hm : singularMap φ₅ ≫
          singularMap (LocalHomology.Cycles.subspaceInclusion Y Xᶜ) =
        singularMap (LocalHomology.Cycles.subspaceInclusion B Aᶜ) ≫ singularMap f := by
      simp only [singularMap,←Functor.map_comp]
      rw [hsq]
    have s₁ := (Category.assoc (LocalHomology.Cycles.relativeChainProjection (TopCat.of (Aᶜ : Set B))
      (Subtype.val ⁻¹' U')) m5 (LocalExcision.Cycles.relativeCoverInclusion Y Xᶜ U)).symm
    have s₂ := (congrArg (fun m => m ≫ LocalExcision.Cycles.relativeCoverInclusion Y Xᶜ U) he).trans
      (Category.assoc _ _ _)
    have s₃ := congrArg (fun m => singularMap φ₅ ≫ m) h₁
    have s₄ := (Category.assoc _ _ _).symm.trans
      (congrArg (fun m => m ≫ LocalHomology.Cycles.relativeChainProjection Y U) hm)
    have s₅ := (Category.assoc _ _ _).trans (congrArg
      (fun m => singularMap (LocalHomology.Cycles.subspaceInclusion B Aᶜ) ≫ m) h₃.symm)
    have s₆ := (Category.assoc _ _ _).symm.trans
      (congrArg (fun m => m ≫ LocalHomology.Cycles.relativeSingularChainsMap f hfU) h₂.symm)
    exact s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans (Category.assoc _ _ _))))))
  have hfm : QuasiIso (LocalHomology.Cycles.relativeSingularChainsMap f hfU) := by
    have : QuasiIso (LocalExcision.Cycles.relativeCoverInclusion B Aᶜ U' ≫
        LocalHomology.Cycles.relativeSingularChainsMap f hfU) :=
      (congrArg (fun m => QuasiIso m) sq).mp
        (@quasiIso_comp _ _ _ _ _ _ _ _ m5 (LocalExcision.Cycles.relativeCoverInclusion Y Xᶜ U)
          _ _ _ h5 e4)
    exact quasiIso_of_comp_left (LocalExcision.Cycles.relativeCoverInclusion B Aᶜ U') _
  have sq2 : LocalHomology.Cycles.relativeSingularChainsMap f hAX ≫
        LocalHomology.Cycles.relativeSingularChainsMap (𝟙 Y) hidY =
      LocalHomology.Cycles.relativeSingularChainsMap (𝟙 B) hidB ≫
        LocalHomology.Cycles.relativeSingularChainsMap f hfU := by
    apply (cancel_epi (LocalHomology.Cycles.relativeChainProjection _ _)).mp
    have c (Z W : TopCat.{0}) (φ : Z ⟶ W) (S : Set Z) (T : Set W) (h : MapsTo φ S T) :
        LocalHomology.Cycles.relativeChainProjection Z S ≫
          LocalHomology.Cycles.relativeSingularChainsMap φ h =
        singularMap φ ≫ LocalHomology.Cycles.relativeChainProjection W T :=
      cokernel.π_desc _ _ _
    have i₁ : singularMap (𝟙 Y) = 𝟙 _ := by simp [singularMap]
    have i₂ : singularMap (𝟙 B) = 𝟙 _ := by simp [singularMap]
    have a₁ := c B Y f A X hAX
    have a₂ := (c Y Y (𝟙 Y) X U hidY).trans
      ((congrArg (fun m => m ≫ LocalHomology.Cycles.relativeChainProjection Y U) i₁).trans
        (Category.id_comp _))
    have a₃ := (c B B (𝟙 B) A U' hidB).trans
      ((congrArg (fun m => m ≫ LocalHomology.Cycles.relativeChainProjection B U') i₂).trans
        (Category.id_comp _))
    have a₄ := c B Y f U' U hfU
    have l := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ LocalHomology.Cycles.relativeSingularChainsMap (𝟙 Y) hidY) a₁).trans
        ((Category.assoc _ _ _).trans (congrArg (fun m => singularMap f ≫ m) a₂)))
    have r := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ LocalHomology.Cycles.relativeSingularChainsMap f hfU) a₃).trans a₄)
    exact l.trans r.symm
  have : QuasiIso (LocalHomology.Cycles.relativeSingularChainsMap f hAX ≫
      LocalHomology.Cycles.relativeSingularChainsMap (𝟙 Y) hidY) := by
    rw [sq2]
    infer_instance
  exact quasiIso_of_comp_right _ (LocalHomology.Cycles.relativeSingularChainsMap (𝟙 Y) hidY)

def radialCarrier (d : ℕ) : Set (Fin (d+1) → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

def radialMin {d : ℕ} (x : Fin (d+1) → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty x

theorem continuous_radialMin (d : ℕ) : Continuous (radialMin (d := d)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ => continuous_apply i

def radialBarycenter (d : ℕ) : Fin (d+1) → ℝ := fun _ => ((d : ℝ)+1)⁻¹

theorem radialBarycenter_mem (d : ℕ) : radialBarycenter d ∈ radialCarrier d := by
  have h : (0 : ℝ) < (d : ℝ)+1 := by positivity
  refine ⟨fun _ => inv_nonneg.mpr h.le,?_⟩
  simp only [radialBarycenter,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ h.ne'

theorem radialMin_nonneg {d : ℕ} {x : Fin (d+1) → ℝ} (hx : x ∈ radialCarrier d) : 0 ≤ radialMin x :=
  Finset.le_inf' _ _ fun i _ => hx.1 i

theorem radialMin_lt {d : ℕ} {x : Fin (d+1) → ℝ} (hx : x ∈ radialCarrier d) (h : x ≠ radialBarycenter d) :
    ((d : ℝ)+1) * radialMin x < 1 := by
  have hd : (0 : ℝ) < (d : ℝ)+1 := by positivity
  by_contra hc
  rw [not_lt] at hc
  refine h (funext fun i => ?_)
  have hle (j : Fin (d+1)) : ((d : ℝ)+1)⁻¹ ≤ x j := by
    have h1 : ((d : ℝ)+1)⁻¹ ≤ radialMin x := by
      rw [inv_le_iff_one_le_mul₀' hd]
      exact hc
    exact h1.trans (Finset.inf'_le _ (Finset.mem_univ j))
  have hsum : ∑ j : Fin (d+1), (x j - ((d : ℝ)+1)⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib,hx.2]
    have := (radialBarycenter_mem d).2
    simp only [radialBarycenter] at this
    rw [this,sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hle j)).mp hsum i
    (Finset.mem_univ i)
  exact sub_eq_zero.mp h0

theorem radialDenominator_pos {d : ℕ} {x : Fin (d+1) → ℝ} (hx : x ∈ radialCarrier d)
    (h : x ≠ radialBarycenter d) (s : I) : 0 < 1 - (s : ℝ) * (((d : ℝ)+1) * radialMin x) := by
  have h1 := radialMin_lt hx h
  have h2 : 0 ≤ ((d : ℝ)+1) * radialMin x := mul_nonneg (by positivity) (radialMin_nonneg hx)
  have h3 : (s : ℝ) * (((d : ℝ)+1) * radialMin x) ≤ ((d : ℝ)+1) * radialMin x :=
    mul_le_of_le_one_left h2 s.2.2
  linarith

def radialPoint {d : ℕ} (s : I) (x : Fin (d+1) → ℝ) : Fin (d+1) → ℝ := fun i =>
  (x i - (s : ℝ) * radialMin x) / (1 - (s : ℝ) * (((d : ℝ)+1) * radialMin x))

theorem radialPoint_mem {d : ℕ} {x : Fin (d+1) → ℝ} (hx : x ∈ radialCarrier d)
    (h : x ≠ radialBarycenter d) (s : I) :
    radialPoint s x ∈ radialCarrier d ∧ radialPoint s x ≠ radialBarycenter d := by
  have hd := radialDenominator_pos hx h s
  have hs : (s : ℝ) * radialMin x ≤ radialMin x := mul_le_of_le_one_left (radialMin_nonneg hx) s.2.2
  have hmem : radialPoint s x ∈ radialCarrier d := by
    refine ⟨fun i => div_nonneg (sub_nonneg.mpr (hs.trans (Finset.inf'_le _ (Finset.mem_univ i)))) hd.le,?_⟩
    simp only [radialPoint,div_eq_mul_inv]
    rw [←Finset.sum_mul,←div_eq_mul_inv,Finset.sum_sub_distrib,hx.2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [show ((d : ℝ)+1) * ((s : ℝ) * radialMin x) = (s : ℝ) * (((d : ℝ)+1) * radialMin x) by ring]
    exact div_self hd.ne'
  refine ⟨hmem,fun hb => h (funext fun i => ?_)⟩
  have hne : ((d : ℝ)+1) ≠ 0 := by positivity
  have h1 := congrFun hb i
  simp only [radialPoint,radialBarycenter] at h1
  rw [div_eq_iff hd.ne'] at h1
  have h2 : ((d : ℝ)+1)⁻¹ * (1 - (s : ℝ) * (((d : ℝ)+1) * radialMin x)) =
      ((d : ℝ)+1)⁻¹ - (s : ℝ) * radialMin x := by
    field_simp
  rw [h2] at h1
  simp only [radialBarycenter]
  linarith

theorem radialPoint_zero {d : ℕ} (x : Fin (d+1) → ℝ) : radialPoint 0 x = x := by
  funext i
  simp [radialPoint]

theorem radialPoint_fix {d : ℕ} (s : I) (x : Fin (d+1) → ℝ) (h : radialMin x = 0) :
    radialPoint s x = x := by
  funext i
  simp [radialPoint,h]

theorem radialPoint_one {d : ℕ} (x : Fin (d+1) → ℝ) : ∃ i, radialPoint 1 x i = 0 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  exact ⟨i,by simp [radialPoint,radialMin,hi]⟩

theorem radialMin_eq_zero {d : ℕ} {x : Fin (d+1) → ℝ} (hx : x ∈ radialCarrier d) (h : ∃ i, x i = 0) :
    radialMin x = 0 := by
  obtain ⟨i,hi⟩ := h
  exact le_antisymm (hi ▸ Finset.inf'_le _ (Finset.mem_univ i)) (radialMin_nonneg hx)

def radialHomeomorph (d : ℕ) : StdSimplex ℝ (Fin (d+1)) ≃ₜ radialCarrier d :=
  (Homeomorph.Set.univ _).symm.trans
    (((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d+1))).homeomorphImage Set.univ).trans
      (Homeomorph.setCongr (by
        rw [Set.image_univ,StdSimplex.range_toFun_comp_weights]
        ext x
        simp [radialCarrier])))

theorem radialHomeomorph_apply (d : ℕ) (t : StdSimplex ℝ (Fin (d+1))) (i : Fin (d+1)) :
    (radialHomeomorph d t).1 i = t.weights i :=
  rfl

theorem mem_range_realization_boundary_iff (d : ℕ) (y : SSet.toTop.obj (Δ[d] : SSet.{0})) :
    y ∈ Set.range (SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι) ↔
      ∃ i, (SimplexCategory.toTopHomeo ⦋d⦌ y).weights i = 0 := by
  let ι := (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι
  let l := SSet.toTop.map ι
  let h := SimplexCategory.toTopHomeo ⦋d⦌
  change y ∈ Set.range l ↔ ∃ i, (h y).weights i = 0
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨n,x,w,rfl⟩ := Novikov.realizationActualSimplex_surjective (∂Δ[d] : SSet.{0}) a
    let θ : n ⟶ ⦋d⦌ := SSet.stdSimplex.objEquiv x.1
    have hθ : ¬Function.Surjective θ.toOrderHom := x.2
    obtain ⟨i,hi⟩ := not_forall.mp hθ
    refine ⟨i,?_⟩
    have e1 : l (Novikov.realizationActualSimplex (∂Δ[d] : SSet.{0}) n x w) =
        SSet.toTop.map (SSet.stdSimplex.map θ)
          (Novikov.realizationActualSimplex (Δ[n.len] : SSet.{0}) n
            (SSet.stdSimplex.objEquiv.symm (𝟙 n)) w) := by
      rw [Novikov.realizationActualSimplex_map (SSet.stdSimplex.map θ)]
      refine (Novikov.realizationActualSimplex_map ι n x w).trans ?_
      exact congrArg (fun z => Novikov.realizationActualSimplex (Δ[d] : SSet.{0}) n z w)
        (SSet.stdSimplex.objEquiv.injective (by
          change θ = 𝟙 _ ≫ θ
          rw [Category.id_comp]))
    rw [e1]
    have e2 := SimplexCategory.toTopHomeo_naturality_apply θ
      (Novikov.realizationActualSimplex (Δ[n.len] : SSet.{0}) n
        (SSet.stdSimplex.objEquiv.symm (𝟙 n)) w)
    change h _ = _ at e2
    rw [e2]
    classical
    change (Finsupp.mapDomain θ.toOrderHom _) i = 0
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j,hj⟩ => hi ⟨j,hj⟩
  · rintro ⟨i,hi⟩
    cases d with
    | zero =>
      have h1 := (radialHomeomorph 0 (h y)).2.2
      change ∑ j : Fin 1, (h y).weights j = 1 at h1
      rw [Fin.sum_univ_one,show (0 : Fin 1) = i from Subsingleton.elim _ _,hi] at h1
      exact absurd h1 zero_ne_one
    | succ m =>
      have hs : ∃ s : StdSimplex ℝ (Fin (m+1)),
          StdSimplex.map (SimplexCategory.δ i).toOrderHom s = h y := by
        have h1 : (fun j => (h y).weights j) ∈ radialCarrier (m+1) := (radialHomeomorph (m+1) (h y)).2
        let w : Fin (m+1) → ℝ := fun j => (h y).weights (i.succAbove j)
        have hw : w ∈ radialCarrier m := by
          refine ⟨fun j => h1.1 _,?_⟩
          have h2 := h1.2
          rw [Fin.sum_univ_succAbove _ i,hi,zero_add] at h2
          exact h2
        refine ⟨(radialHomeomorph m).symm ⟨w,hw⟩,?_⟩
        apply (radialHomeomorph (m+1)).injective
        apply Subtype.ext
        funext k
        classical
        change (Finsupp.mapDomain i.succAbove ((radialHomeomorph m).symm ⟨w,hw⟩).weights) k = (h y).weights k
        have hc (j : Fin (m+1)) : ((radialHomeomorph m).symm ⟨w,hw⟩).weights j = w j :=
          (radialHomeomorph_apply m _ j).symm.trans
            (congrArg (fun z => z.1 j) ((radialHomeomorph m).apply_symm_apply ⟨w,hw⟩))
        by_cases hk : k = i
        · subst hk
          rw [hi]
          exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j,hj⟩ => Fin.succAbove_ne k j hj
        · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk
          rw [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,hc]
      obtain ⟨s,hs⟩ := hs
      refine ⟨SSet.toTop.map (SSet.boundary.ι i) (⦋m⦌.toTopHomeo.symm s),?_⟩
      have e2 := SimplexCategory.toTopHomeo_symm_naturality_apply (SimplexCategory.δ i) s
      have e3 : l (SSet.toTop.map (SSet.boundary.ι i) (⦋m⦌.toTopHomeo.symm s)) =
          SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ i)) (⦋m⦌.toTopHomeo.symm s) := by
        change (SSet.toTop.map (SSet.boundary.ι i) ≫ l) (⦋m⦌.toTopHomeo.symm s) = _
        rw [←Functor.map_comp,SSet.boundary.ι_ι]
        rfl
      refine e3.trans (e2.symm.trans ?_)
      exact h.symm_apply_eq.mpr hs

theorem quasiIso_relative_attach (d : ℕ) {X Y : SSet.{0}} (t : (∂Δ[d] : SSet.{0}) ⟶ X) (r : X ⟶ Y)
    (b : (Δ[d] : SSet.{0}) ⟶ Y) (sq : IsPushout t (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι r b)
    [Mono r] (hAC : MapsTo (SSet.toTop.map b)
      (range (SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι)) (range (SSet.toTop.map r))) :
    QuasiIso (LocalHomology.Cycles.relativeSingularChainsMap (SSet.toTop.map b) hAC) := by
  let ι := (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι
  let l := SSet.toTop.map ι
  let f := SSet.toTop.map b
  let g := SSet.toTop.map r
  let u := SSet.toTop.map t
  have sq' : IsPushout u l g f := sq.map SSet.toTop
  have T : IsPushout ((forget TopCat).map u) ((forget TopCat).map l) ((forget TopCat).map g)
      ((forget TopCat).map f) := sq'.map (forget TopCat)
  have hl : IsClosedEmbedding l := Novikov.realization_mono_closedEmbedding ι
  have hg : IsClosedEmbedding g := Novikov.realization_mono_closedEmbedding r
  have hcomm (a : SSet.toTop.obj (∂Δ[d] : SSet.{0})) : f (l a) = g (u a) :=
    (ConcreteCategory.congr_hom sq'.w a).symm
  have hpull (y : SSet.toTop.obj (Δ[d] : SSet.{0})) (x : SSet.toTop.obj X) (h : g x = f y) :
      ∃ a, u a = x ∧ l a = y := by
    have P := Types.isPullback_of_isPushout T.flip (by exact hl.injective)
    exact Types.exists_of_isPullback P.flip x y h
  have hsplit (y : SSet.toTop.obj Y) : (∃ x, g x = y) ∨ ∃ z, f z = y :=
    Types.eq_or_eq_of_isPushout T y
  let A : Set (SSet.toTop.obj (Δ[d] : SSet.{0})) := Set.range l
  let C : Set (SSet.toTop.obj Y) := Set.range g
  have hpre (y : SSet.toTop.obj (Δ[d] : SSet.{0})) (h : f y ∈ C) : y ∈ A := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨a,_,ha⟩ := hpull y x hx
    exact ⟨a,ha⟩
  have hinj : InjOn f Aᶜ := by
    classical
    intro y hy y' hy' h
    let φ : SSet.toTop.obj (Δ[d] : SSet.{0}) → Option (SSet.toTop.obj (Δ[d] : SSet.{0})) :=
      fun z => if z ∈ A then none else some z
    have w : (forget TopCat).map u ≫ TypeCat.ofHom (fun _ => (none : Option _)) =
        (forget TopCat).map l ≫ TypeCat.ofHom φ := by
      apply ConcreteCategory.hom_ext
      intro a
      change none = φ (l a)
      exact (ite_eq_left (mem_range_self a)).symm
    have e (z : SSet.toTop.obj (Δ[d] : SSet.{0})) : (T.desc _ _ w) (f z) = φ z :=
      ConcreteCategory.congr_hom (T.inr_desc _ _ w) z
    have h1 : φ y = φ y' := (e y).symm.trans ((congrArg (T.desc _ _ w) h).trans (e y'))
    simp only [φ,ite_eq_right (show y ∉ A from hy),ite_eq_right (show y' ∉ A from hy'),
      Option.some.injEq] at h1
    exact h1
  have hsurj : Cᶜ ⊆ f '' Aᶜ := by
    intro y hy
    rcases hsplit y with ⟨x,hx⟩ | ⟨z,hz⟩
    · exact absurd ⟨x,hx⟩ hy
    · refine ⟨z,fun ⟨a,ha⟩ => hy ?_,hz⟩
      exact ⟨u a,(hcomm a).symm.trans (by rw [ha,hz])⟩
  have hiso (W : Set (SSet.toTop.obj Y)) (h₁ : IsOpen (g ⁻¹' W)) (h₂ : IsOpen (f ⁻¹' W)) :
      IsOpen W := by
    refine (TopCat.isOpen_iff_of_isColimit _ sq'.isColimit W).mpr fun j => ?_
    rcases j with _ | _ | _
    · exact h₁.preimage u.hom.continuous
    · exact h₁
    · exact h₂
  have hopen (W : Set (SSet.toTop.obj (Δ[d] : SSet.{0}))) (hW : IsOpen W) (hWA : W ⊆ Aᶜ) :
      IsOpen (f '' W) := by
    refine hiso _ ?_ ?_
    · have e : g ⁻¹' (f '' W) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x ⟨z,hz,h⟩ => ?_
        exact hWA hz (hpre z ⟨x,h.symm⟩)
      rw [e]
      exact isOpen_empty
    · have e : f ⁻¹' (f '' W) = W := by
        refine Set.Subset.antisymm (fun z ⟨w,hw,h⟩ => ?_) (Set.subset_preimage_image _ _)
        by_cases hz : z ∈ A
        · exact absurd (hpre w (h.symm ▸ hAC hz)) (hWA hw)
        · exact hinj (hWA hw) hz h ▸ hw
      rw [e]
      exact hW
  have hquot : IsQuotientMap (Sum.elim (Subtype.val : C → SSet.toTop.obj Y) f) := by
    refine ⟨.of_isOpen_preimage_iff_isOpen fun W => ?_,fun y => ?_⟩
    · refine ⟨fun h => ?_,fun h => h.preimage
        (Continuous.sumElim continuous_subtype_val f.hom.continuous)⟩
      obtain ⟨h₁,h₂⟩ := isOpen_sum_iff.mp h
      refine hiso W ?_ h₂
      have e : g ⁻¹' W = (fun x => (⟨g x,mem_range_self x⟩ : C)) ⁻¹'
          (Sum.inl ⁻¹' (Sum.elim (Subtype.val : C → SSet.toTop.obj Y) f ⁻¹' W)) := rfl
      rw [e]
      exact h₁.preimage (g.hom.continuous.subtype_mk _)
    · rcases hsplit y with ⟨x,hx⟩ | ⟨z,hz⟩
      · exact ⟨Sum.inl ⟨y,x,hx⟩,rfl⟩
      · exact ⟨Sum.inr z,hz⟩
  let h := SimplexCategory.toTopHomeo ⦋d⦌
  let e : SSet.toTop.obj (Δ[d] : SSet.{0}) ≃ₜ radialCarrier d := h.trans (radialHomeomorph d)
  have hA (y : SSet.toTop.obj (Δ[d] : SSet.{0})) : y ∈ A ↔ ∃ i, (e y).1 i = 0 :=
    mem_range_realization_boundary_iff d y
  have hbary : e.symm ⟨radialBarycenter d,radialBarycenter_mem d⟩ ∉ A := by
    rw [hA]
    rintro ⟨i,hi⟩
    rw [e.apply_symm_apply] at hi
    have : (0 : ℝ) < ((d : ℝ)+1)⁻¹ := by positivity
    exact this.ne' hi
  let β := e.symm ⟨radialBarycenter d,radialBarycenter_mem d⟩
  have hne (y : ({β}ᶜ : Set (SSet.toTop.obj (Δ[d] : SSet.{0})))) : (e y.1).1 ≠ radialBarycenter d := by
    intro hy
    refine y.2 ?_
    change y.1 = β
    rw [←e.symm_apply_apply y.1]
    exact congrArg e.symm (Subtype.ext hy)
  have hmem (z : I × ({β}ᶜ : Set (SSet.toTop.obj (Δ[d] : SSet.{0})))) :=
    radialPoint_mem (e z.2.1).2 (hne z.2) z.1
  let H : C(I × ({β}ᶜ : Set (SSet.toTop.obj (Δ[d] : SSet.{0}))),
      ({β}ᶜ : Set (SSet.toTop.obj (Δ[d] : SSet.{0})))) :=
    ⟨fun z => ⟨e.symm ⟨radialPoint z.1 (e z.2.1).1,(hmem z).1⟩,fun hc => (hmem z).2 (by
      have h1 := congrArg (fun w => (e w).1) (show e.symm ⟨radialPoint z.1 (e z.2.1).1,(hmem z).1⟩ = β from hc)
      simpa only [β,e.apply_symm_apply] using h1)⟩,by
      refine Continuous.subtype_mk (e.symm.continuous.comp (Continuous.subtype_mk ?_ _)) _
      have hc : Continuous fun z : I × ({β}ᶜ : Set (SSet.toTop.obj (Δ[d] : SSet.{0}))) => (e z.2.1).1 :=
        continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.comp continuous_snd))
      have hm := (continuous_radialMin d).comp hc
      have hs : Continuous fun z : I × ({β}ᶜ : Set (SSet.toTop.obj (Δ[d] : SSet.{0}))) => (z.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      refine continuous_pi fun i => Continuous.div (((continuous_apply i).comp hc).sub (hs.mul hm))
        (continuous_const.sub (hs.mul (continuous_const.mul hm))) fun z => ?_
      exact (radialDenominator_pos (e z.2.1).2 (hne z.2) z.1).ne'⟩
  exact quasiIso_relative_of_attach f hAC hg.isClosed_range hl.isClosed_range hpre hopen hinj
    hsurj hquot β hbary
    (by
      have : T2Space (SSet.toTop.obj (Δ[d] : SSet.{0})) := e.symm.t2Space
      exact isClosed_singleton)
    (by
      have : T1Space (Novikov.RealizationModel Y) := Novikov.realizationModel_t1Space Y
      have : T1Space (SSet.toTop.obj Y) :=
        (TopCat.homeoOfIso (Novikov.realizationModelIso Y)).symm.t1Space
      exact isClosed_singleton) H
    (fun y => by
      apply Subtype.ext
      change e.symm ⟨radialPoint 0 (e y.1).1,_⟩ = y.1
      conv_rhs => rw [←e.symm_apply_apply y.1]
      exact congrArg e.symm (Subtype.ext (radialPoint_zero _)))
    (fun y => by
      rw [hA]
      change ∃ i, (e (e.symm ⟨radialPoint 1 (e y.1).1,_⟩)).1 i = 0
      rw [e.apply_symm_apply]
      exact radialPoint_one _)
    (fun s y hy => by
      apply Subtype.ext
      change e.symm ⟨radialPoint s (e y.1).1,_⟩ = y.1
      conv_rhs => rw [←e.symm_apply_apply y.1]
      exact congrArg e.symm (Subtype.ext (radialPoint_fix s _
        (radialMin_eq_zero (e y.1).2 ((hA _).mp hy)))))

theorem quasiIso_cokernel_of_embedding {A' B X Y : TopCat.{0}} (l : A' ⟶ B) (g : X ⟶ Y)
    (u : A' ⟶ X) (f : B ⟶ Y) (hl : IsEmbedding l) (hg : IsEmbedding g)
    (hAC : MapsTo f (range l) (range g))
    (hH : QuasiIso (LocalHomology.Cycles.relativeSingularChainsMap f hAC))
    (wf : singularMap l ≫ singularMap f = singularMap u ≫ singularMap g) :
    QuasiIso (cokernel.map (singularMap l) (singularMap g) (singularMap u) (singularMap f) wf) := by
  let A : Set B := range l
  let C : Set Y := range g
  have : Mono (singularMap l) := mono_singularMap l hl.injective
  have : Mono (singularMap g) := mono_singularMap g hg.injective
  have : Mono (singularMap (LocalHomology.Cycles.subspaceInclusion (B) A)) :=
    mono_singularMap _ Subtype.val_injective
  have : Mono (singularMap (LocalHomology.Cycles.subspaceInclusion (Y) C)) :=
    mono_singularMap _ Subtype.val_injective
  let φ : A' ⟶ TopCat.of A :=
    TopCat.ofHom ⟨fun a => ⟨l a,mem_range_self a⟩,l.hom.continuous.subtype_mk _⟩
  let ψ : X ⟶ TopCat.of C :=
    TopCat.ofHom ⟨fun x => ⟨g x,mem_range_self x⟩,g.hom.continuous.subtype_mk _⟩
  have hφ : φ ≫ LocalHomology.Cycles.subspaceInclusion B A = l := rfl
  have hψ : ψ ≫ LocalHomology.Cycles.subspaceInclusion Y C = g := rfl
  have hhom {Z W : TopCat.{0}} (m : Z ⟶ W) (hm : IsHomeomorph m) : QuasiIso (singularMap m) := by
    let e := hm.homeomorph m
    have h : m = (TopCat.isoOfHomeo (X := Z) (Y := W) e).hom := by
      apply TopCat.hom_ext
      exact ContinuousMap.ext fun _ => rfl
    have : IsIso m := h ▸ inferInstance
    have : IsIso (singularMap m) := inferInstanceAs (IsIso (chainFunctor.map (TopCat.toSSet.map m)))
    infer_instance
  have hφh : IsHomeomorph φ := by
    refine isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨hl.codRestrict _ _,fun ⟨_,a,ha⟩ => ⟨a,Subtype.ext ha⟩⟩
  have hψh : IsHomeomorph ψ := by
    refine isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨hg.codRestrict _ _,fun ⟨_,x,hx⟩ => ⟨x,Subtype.ext hx⟩⟩
  have wA : singularMap l ≫ 𝟙 _ = singularMap φ ≫
      singularMap (LocalHomology.Cycles.subspaceInclusion (B) A) := by
    rw [Category.comp_id]
    exact (congrArg (fun m => singularMap m) hφ).symm.trans
      (by simp only [singularMap,←Functor.map_comp])
  have wC : singularMap g ≫ 𝟙 _ = singularMap ψ ≫
      singularMap (LocalHomology.Cycles.subspaceInclusion (Y) C) := by
    rw [Category.comp_id]
    exact (congrArg (fun m => singularMap m) hψ).symm.trans
      (by simp only [singularMap,←Functor.map_comp])
  have qA : QuasiIso (cokernel.map (singularMap l)
      (singularMap (LocalHomology.Cycles.subspaceInclusion (B) A))
      (singularMap φ) (𝟙 _) wA) :=
    quasiIso_relative _ _ _ _ wA (hhom φ hφh) inferInstance
  have qC : QuasiIso (cokernel.map (singularMap g)
      (singularMap (LocalHomology.Cycles.subspaceInclusion (Y) C))
      (singularMap ψ) (𝟙 _) wC) :=
    quasiIso_relative _ _ _ _ wC (hhom ψ hψh) inferInstance
  have square : cokernel.map (singularMap l) (singularMap g) (singularMap u) (singularMap f) wf ≫
        cokernel.map (singularMap g)
          (singularMap (LocalHomology.Cycles.subspaceInclusion (Y) C))
          (singularMap ψ) (𝟙 _) wC =
      cokernel.map (singularMap l)
          (singularMap (LocalHomology.Cycles.subspaceInclusion (B) A))
          (singularMap φ) (𝟙 _) wA ≫ LocalHomology.Cycles.relativeSingularChainsMap f hAC := by
    apply (cancel_epi (cokernel.π (singularMap l))).mp
    have c₁ := cokernel.π_desc (singularMap l) (singularMap f ≫ cokernel.π (singularMap g))
      (show singularMap l ≫ singularMap f ≫ cokernel.π (singularMap g) = 0 by
        rw [←Category.assoc,wf,Category.assoc,cokernel.condition,comp_zero])
    have c₂ : cokernel.π (singularMap g) ≫ cokernel.map (singularMap g)
          (singularMap (LocalHomology.Cycles.subspaceInclusion (Y) C))
          (singularMap ψ) (𝟙 _) wC =
        cokernel.π (singularMap (LocalHomology.Cycles.subspaceInclusion (Y) C)) :=
      (cokernel.π_desc _ _ _).trans (Category.id_comp _)
    have c₃ : cokernel.π (singularMap l) ≫ cokernel.map (singularMap l)
          (singularMap (LocalHomology.Cycles.subspaceInclusion (B) A))
          (singularMap φ) (𝟙 _) wA =
        cokernel.π (singularMap
          (LocalHomology.Cycles.subspaceInclusion (B) A)) :=
      (cokernel.π_desc _ _ _).trans (Category.id_comp _)
    have c₄ : cokernel.π (singularMap
          (LocalHomology.Cycles.subspaceInclusion (B) A)) ≫
          LocalHomology.Cycles.relativeSingularChainsMap f hAC =
        singularMap f ≫ cokernel.π (singularMap
          (LocalHomology.Cycles.subspaceInclusion (Y) C)) :=
      cokernel.π_desc _ _ _
    have lhs := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ cokernel.map (singularMap g)
          (singularMap (LocalHomology.Cycles.subspaceInclusion (Y) C))
          (singularMap ψ) (𝟙 _) wC) c₁).trans
        ((Category.assoc _ _ _).trans (congrArg (fun m => singularMap f ≫ m) c₂)))
    have rhs := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ LocalHomology.Cycles.relativeSingularChainsMap f hAC) c₃).trans c₄)
    exact lhs.trans rhs.symm
  have : QuasiIso (cokernel.map (singularMap l) (singularMap g) (singularMap u) (singularMap f) wf ≫
      cokernel.map (singularMap g)
        (singularMap (LocalHomology.Cycles.subspaceInclusion (Y) C))
        (singularMap ψ) (𝟙 _) wC) := by
    rw [square]
    exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ qA hH
  exact quasiIso_of_comp_right _ (cokernel.map (singularMap g)
    (singularMap (LocalHomology.Cycles.subspaceInclusion (Y) C))
    (singularMap ψ) (𝟙 _) wC)

theorem comparison_attach (d : ℕ) {X Y : SSet.{0}} (t : (∂Δ[d] : SSet.{0}) ⟶ X) (r : X ⟶ Y)
    (b : (Δ[d] : SSet.{0}) ⟶ Y) (sq : IsPushout t (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι r b)
    [Mono r] (wf : singularMap (SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι) ≫
        singularMap (SSet.toTop.map b) =
      singularMap (SSet.toTop.map t) ≫ singularMap (SSet.toTop.map r)) :
    QuasiIso (cokernel.map
      (singularMap (SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι))
      (singularMap (SSet.toTop.map r))
      (singularMap (SSet.toTop.map t)) (singularMap (SSet.toTop.map b)) wf) := by
  have hw : SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι ≫ SSet.toTop.map b =
      SSet.toTop.map t ≫ SSet.toTop.map r := by
    rw [←Functor.map_comp,←Functor.map_comp,sq.w]
  have hAC : MapsTo (SSet.toTop.map b)
      (range (SSet.toTop.map (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι)) (range (SSet.toTop.map r)) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨SSet.toTop.map t a,(ConcreteCategory.congr_hom hw a).symm⟩
  exact quasiIso_cokernel_of_embedding _ _ _ _
    (Novikov.realization_mono_closedEmbedding
      (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι).isEmbedding
    (Novikov.realization_mono_closedEmbedding r).isEmbedding hAC
    (quasiIso_relative_attach d t r b sq hAC) wf

instance preservesColimitsOfShape_chainFunctor {J : Type} [SmallCategory J] :
    PreservesColimitsOfShape J chainFunctor := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  have e : (evaluation _ _).obj (op ⦋n⦌) ⋙ sigmaConst.obj (ModuleCat.of ℤ ℤ) ≅
      chainFunctor ⋙ HomologicalComplex.eval _ _ n :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id _).trans (Category.id_comp _).symm
  exact preservesColimitsOfShape_of_natIso e

theorem comparison_pushout {A' B X Y : SSet.{0}} (t : A' ⟶ X) (l : A' ⟶ B) (r : X ⟶ Y)
    (b : B ⟶ Y) (sq : IsPushout t l r b) [Mono l] [Mono r]
    (wf : singularMap (SSet.toTop.map l) ≫ singularMap (SSet.toTop.map b) =
      singularMap (SSet.toTop.map t) ≫ singularMap (SSet.toTop.map r))
    (hrel : QuasiIso (cokernel.map (singularMap (SSet.toTop.map l)) (singularMap (SSet.toTop.map r))
      (singularMap (SSet.toTop.map t)) (singularMap (SSet.toTop.map b)) wf))
    (hA : Comparison A') (hB : Comparison B) (hX : Comparison X) : Comparison Y := by
  have hl : Mono (singularMap (SSet.toTop.map l)) :=
    mono_singularMap _ (Novikov.realization_mono_closedEmbedding l).injective
  have hr : Mono (singularMap (SSet.toTop.map r)) :=
    mono_singularMap _ (Novikov.realization_mono_closedEmbedding r).injective
  have : Mono (chainFunctor.map l) := mono_chainFunctor_map l
  have : Mono (chainFunctor.map r) := mono_chainFunctor_map r
  have S : IsPushout (chainFunctor.map l) (chainFunctor.map t) (chainFunctor.map b)
      (chainFunctor.map r) := (sq.map chainFunctor).flip
  have hi : IsIso (cokernel.map (chainFunctor.map l) (chainFunctor.map r) (chainFunctor.map t)
      (chainFunctor.map b) S.w) := isIso_cokernel_map_of_isPushout S
  have wl := (comparison_square l).symm
  have wr := (comparison_square r).symm
  have wl' : chainFunctor.map l ≫ chainFunctor.map (realizationUnit B) =
      chainFunctor.map (realizationUnit A') ≫ singularMap (SSet.toTop.map l) := wl.symm
  have wr' : chainFunctor.map r ≫ chainFunctor.map (realizationUnit Y) =
      chainFunctor.map (realizationUnit X) ≫ singularMap (SSet.toTop.map r) := wr.symm
  have q₁ := quasiIso_relative (chainFunctor.map l) (singularMap (SSet.toTop.map l)) _ _ wl' hA hB
  have sqeq : cokernel.map (chainFunctor.map l) (chainFunctor.map r) (chainFunctor.map t)
        (chainFunctor.map b) S.w ≫
      cokernel.map (chainFunctor.map r) (singularMap (SSet.toTop.map r))
        (chainFunctor.map (realizationUnit X)) (chainFunctor.map (realizationUnit Y)) wr' =
      cokernel.map (chainFunctor.map l) (singularMap (SSet.toTop.map l))
          (chainFunctor.map (realizationUnit A')) (chainFunctor.map (realizationUnit B)) wl' ≫
        cokernel.map (singularMap (SSet.toTop.map l)) (singularMap (SSet.toTop.map r))
          (singularMap (SSet.toTop.map t)) (singularMap (SSet.toTop.map b)) wf := by
    apply (cancel_epi (cokernel.π (chainFunctor.map l))).mp
    have c {P Q P' Q' : ChainComplex (ModuleCat.{0} ℤ) ℕ} (i : P ⟶ Q) (i' : P' ⟶ Q') (f : P ⟶ P')
        (g : Q ⟶ Q') (w : i ≫ g = f ≫ i') :
        cokernel.π i ≫ cokernel.map i i' f g w = g ≫ cokernel.π i' :=
      cokernel.π_desc _ _ _
    have lhs := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ cokernel.map (chainFunctor.map r) (singularMap (SSet.toTop.map r))
          (chainFunctor.map (realizationUnit X)) (chainFunctor.map (realizationUnit Y)) wr')
        (c _ _ _ _ S.w)).trans ((Category.assoc _ _ _).trans
          ((congrArg (fun m => chainFunctor.map b ≫ m) (c _ _ _ _ wr')).trans
            (Category.assoc _ _ _).symm)))
    have rhs := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ cokernel.map (singularMap (SSet.toTop.map l))
          (singularMap (SSet.toTop.map r)) (singularMap (SSet.toTop.map t))
          (singularMap (SSet.toTop.map b)) wf) (c _ _ _ _ wl')).trans ((Category.assoc _ _ _).trans
            ((congrArg (fun m => chainFunctor.map (realizationUnit B) ≫ m) (c _ _ _ _ wf)).trans
              (Category.assoc _ _ _).symm)))
    exact lhs.trans ((congrArg (fun m => m ≫ cokernel.π (singularMap (SSet.toTop.map r)))
      (comparison_square b)).trans rhs.symm)
  have q₂ : QuasiIso (cokernel.map (chainFunctor.map r) (singularMap (SSet.toTop.map r))
      (chainFunctor.map (realizationUnit X)) (chainFunctor.map (realizationUnit Y)) wr') := by
    have : QuasiIso (cokernel.map (chainFunctor.map l) (chainFunctor.map r) (chainFunctor.map t)
          (chainFunctor.map b) S.w ≫
        cokernel.map (chainFunctor.map r) (singularMap (SSet.toTop.map r))
          (chainFunctor.map (realizationUnit X)) (chainFunctor.map (realizationUnit Y)) wr') := by
      rw [sqeq]
      exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ q₁ hrel
    exact quasiIso_of_comp_left (cokernel.map (chainFunctor.map l) (chainFunctor.map r)
      (chainFunctor.map t) (chainFunctor.map b) S.w) _
  exact quasiIso_total (chainFunctor.map r) (singularMap (SSet.toTop.map r)) _ _ wr' hX q₂

open SSet in
theorem isPushout_attach (Y : SSet.{0}) (A : Y.Subcomplex) (d : ℕ) (x : Y _⦋d⦌)
    (hx : x ∈ Y.nonDegenerate d) (hxA : x ∉ A.obj (op ⦋d⦌))
    (ht : Subcomplex.range ((∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm x) ≤ A)
    (hb : Subcomplex.range (SSet.yonedaEquiv.symm x) ≤ A ⊔ Subcomplex.ofSimplex x) :
    IsPushout (Subcomplex.lift _ ht) (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι
      (Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ Subcomplex.ofSimplex x))
      (Subcomplex.lift _ hb) := by
  have hface (n : ℕ) (y : (Δ[d] : SSet.{0}) _⦋n⦌) (hy : Y.map (SSet.stdSimplex.objEquiv y).op x ∈
      A.obj (op ⦋n⦌)) : y ∈ (∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).obj (op ⦋n⦌) := by
    intro hs
    have : Epi (SSet.stdSimplex.objEquiv y) := SimplexCategory.epi_iff_surjective.mpr hs
    have := isSplitEpi_of_epi (SSet.stdSimplex.objEquiv y)
    have h := A.map (section_ (SSet.stdSimplex.objEquiv y)).op hy
    change Y.map (section_ (SSet.stdSimplex.objEquiv y)).op
      (Y.map (SSet.stdSimplex.objEquiv y).op x) ∈ A.obj (op ⦋d⦌) at h
    rw [←Functor.map_comp_apply,←op_comp,IsSplitEpi.id,op_id,Functor.map_id_apply] at h
    exact hxA h
  refine ⟨⟨rfl⟩,⟨evaluationJointlyReflectsColimits _ fun ⟨⟨n⟩⟩ => ?_⟩⟩
  refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
  have hinj : Mono ((Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ Subcomplex.ofSimplex x)).app
      (op ⦋n⦌)) := by
    rw [mono_iff_injective]
    intro a a' h
    have e := congrArg Subtype.val h
    exact Subtype.ext e
  refine @Types.isPushout_of_isPullback_of_mono' _ _ _ _ _ _ _ _ ?_ hinj ?_ ?_
  · refine (Types.isPullback_iff _ _ _ _).mpr ⟨rfl,fun a a' h => ?_,fun a y h => ?_⟩
    · exact Subtype.ext h.2
    · let a₀ : A.obj (op ⦋n⦌) := a
      have e : a₀.1 = Y.map (SSet.stdSimplex.objEquiv y).op x := congrArg Subtype.val h
      have hy := hface n y (e ▸ a₀.2)
      exact ⟨⟨y,hy⟩,Subtype.ext e.symm,rfl⟩
  · refine Set.eq_univ_of_forall fun ⟨z,hz⟩ => ?_
    rcases hz with hz | hz
    · exact Or.inl ⟨⟨z,hz⟩,rfl⟩
    · obtain ⟨f,hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff x z).mp hz
      exact Or.inr ⟨SSet.stdSimplex.objEquiv.symm f,Subtype.ext hf⟩
  · intro y y' hy hy' h
    have epi (z : (Δ[d] : SSet.{0}) _⦋n⦌)
        (hz : z ∉ Set.range (((∂Δ[d] : (Δ[d] : SSet.{0}).Subcomplex).ι).app (op ⦋n⦌))) :
        Epi (SSet.stdSimplex.objEquiv z) := by
      refine SimplexCategory.epi_iff_surjective.mpr (not_not.mp fun hn => hz ?_)
      exact ⟨⟨z,hn⟩,rfl⟩
    have := epi y hy
    have := epi y' hy'
    have e : Y.map (SSet.stdSimplex.objEquiv y).op x = Y.map (SSet.stdSimplex.objEquiv y').op x :=
      congrArg Subtype.val h
    exact SSet.stdSimplex.objEquiv.injective (Y.unique_nonDegenerate_map _
      (SSet.stdSimplex.objEquiv y) ⟨x,hx⟩ rfl (SSet.stdSimplex.objEquiv y') ⟨x,hx⟩ e)

theorem comparison_of_iso {S T : SSet.{0}} (e : S ≅ T) (h : Comparison S) : Comparison T := by
  have : IsIso (chainFunctor.map e.hom) := inferInstance
  have : IsIso (singularMap (SSet.toTop.map e.hom)) := by
    have : IsIso (SSet.toTop.map e.hom) := inferInstance
    have : IsIso (TopCat.toSSet.map (SSet.toTop.map e.hom)) := inferInstance
    exact inferInstanceAs (IsIso (chainFunctor.map (TopCat.toSSet.map (SSet.toTop.map e.hom))))
  have hS : QuasiIso (chainFunctor.map (realizationUnit S)) := h
  have : QuasiIso (chainFunctor.map e.hom ≫ chainFunctor.map (realizationUnit T)) := by
    rw [comparison_square]
    infer_instance
  exact quasiIso_of_comp_left (chainFunctor.map e.hom) _

theorem comparison_empty (S : SSet.{0}) (h : ∀ n, IsEmpty (S.obj n)) : Comparison S := by
  refine comparison_of_isIso_unit S fun n => ⟨fun a => ((h n).false a).elim,fun y => ?_⟩
  obtain ⟨m,x,_,_⟩ := Novikov.realizationActualSimplex_surjective S
    (TopCat.toSSetObjEquiv _ _ y (Classical.choice inferInstance))
  exact ((h _).false x).elim

theorem comparison_of_finite_dim (d : ℕ) :
    ∀ (S : SSet.{0}) [S.Finite] [S.HasDimensionLT d], Comparison S := by
  induction d with
  | zero =>
    intro S _ _
    refine comparison_empty S fun n => ⟨fun a => ?_⟩
    have h0 : S.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a ∈ S.nonDegenerate 0 := by
      rw [SSet.nonDegenerate_zero]
      exact Set.mem_univ _
    rw [S.nonDegenerate_eq_empty_of_hasDimensionLT 0 0 le_rfl] at h0
    exact h0
  | succ d ih =>
    intro S _ _
    let P (B : S.Subcomplex) : Set S.N := Set.ofPred fun z => z.simplex ∈ B.obj (op ⦋z.dim⦌)
    have key : ∀ (N : ℕ) (B : S.Subcomplex), (P B).ncard = N → Comparison (B : SSet.{0}) := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih' =>
        intro B hN
        rcases (P B).eq_empty_or_nonempty with he | hne
        · refine comparison_empty _ fun n => ⟨fun a => ?_⟩
          let v : S.obj (op ⦋0⦌) := S.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a.1
          have hv : v ∈ B.obj (op ⦋0⦌) := B.map _ a.2
          have hnd : v ∈ S.nonDegenerate 0 := by
            rw [SSet.nonDegenerate_zero]
            exact Set.mem_univ _
          have : SSet.N.mk v hnd ∈ P B := hv
          rw [he] at this
          exact this
        obtain ⟨z₀,hzB,hmax⟩ := Set.exists_max_image _ (fun z : S.N => z.dim) (Set.toFinite _) hne
        obtain ⟨m,x,hx,rfl⟩ : ∃ (m : ℕ) (x : S _⦋m⦌) (hx : x ∈ S.nonDegenerate m),
            z₀ = SSet.N.mk x hx := ⟨z₀.dim,z₀.simplex,z₀.nonDegenerate,rfl⟩
        change x ∈ B.obj (op ⦋m⦌) at hzB
        have hm : m ≤ d := Nat.lt_succ_iff.mp (S.dim_lt_of_nonDegenerate ⟨x,hx⟩ (d+1))
        let z : S.N := SSet.N.mk x hx
        let A : S.Subcomplex :=
          (⨆ w : {w : S.N // w.simplex ∈ B.obj (op ⦋w.dim⦌) ∧ w ≠ z},
            SSet.Subcomplex.ofSimplex w.1.simplex) ⊔
          SSet.Subcomplex.range ((∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm x)
        have hrange : SSet.Subcomplex.range (SSet.yonedaEquiv.symm x) =
            SSet.Subcomplex.ofSimplex x := by
          rw [SSet.Subcomplex.range_eq_ofSimplex,Equiv.apply_symm_apply]
        have hxB : SSet.Subcomplex.ofSimplex x ≤ B := (SSet.Subcomplex.ofSimplex_le_iff _ _).mpr hzB
        have hAB : A ≤ B := by
          refine sup_le (iSup_le fun w => (SSet.Subcomplex.ofSimplex_le_iff _ _).mpr w.2.1) ?_
          refine le_trans ?_ (hrange.le.trans hxB)
          rintro k _ ⟨y,rfl⟩
          exact ⟨y.1,rfl⟩
        have hxA : x ∉ A.obj (op ⦋m⦌) := by
          rintro (h | ⟨y,hy⟩)
          · simp only [Subfunctor.iSup_obj,Set.mem_iUnion] at h
            obtain ⟨⟨w,hwB,hwz⟩,h⟩ := h
            obtain ⟨f,hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff w.simplex x).mp h
            have key : ∀ (k : ℕ) (y : S _⦋k⦌) (hy : y ∈ S.nonDegenerate k) (f : ⦋m⦌ ⟶ ⦋k⦌),
                S.map f.op y = x → k ≤ m → SSet.N.mk y hy = SSet.N.mk x hx := by
              intro k y hy f hf h2
              have : Mono f := S.mono_of_nonDegenerate ⟨x,hx⟩ f y hf
              have h1 : m ≤ k := SimplexCategory.len_le_of_mono f
              obtain rfl : k = m := le_antisymm h2 h1
              obtain rfl := SimplexCategory.eq_id_of_mono f
              change S.map (𝟙 ⦋k⦌).op y = x at hf
              rw [op_id,Functor.map_id_apply] at hf
              subst hf
              rfl
            exact hwz (key w.dim w.simplex w.nonDegenerate f hf (hmax w hwB))
          · have e : S.map (SSet.stdSimplex.objEquiv y.1).op x = x := hy
            have : Mono (SSet.stdSimplex.objEquiv y.1) := S.mono_of_nonDegenerate ⟨x,hx⟩ _ x e
            have h1 := SimplexCategory.eq_id_of_mono (SSet.stdSimplex.objEquiv y.1)
            refine y.2 ?_
            change Function.Surjective (SSet.stdSimplex.objEquiv y.1).toOrderHom
            rw [h1]
            exact Function.surjective_id
        have hsup : A ⊔ SSet.Subcomplex.ofSimplex x = B := by
          refine le_antisymm (sup_le hAB hxB) ?_
          rw [SSet.Subcomplex.le_iff_contains_nonDegenerate]
          intro k y hyB
          by_cases h : SSet.N.mk y.1 y.2 = z
          · have e : SSet.Subcomplex.ofSimplex y.1 = SSet.Subcomplex.ofSimplex x :=
              congrArg (fun w : S.N => SSet.Subcomplex.ofSimplex w.simplex) h
            exact Or.inr (e.le _ (SSet.Subcomplex.mem_ofSimplex_obj y.1))
          · refine Or.inl (Or.inl ?_)
            simp only [Subfunctor.iSup_obj,Set.mem_iUnion]
            exact ⟨⟨SSet.N.mk y.1 y.2,hyB,h⟩,SSet.Subcomplex.mem_ofSimplex_obj y.1⟩
        have hlt : (P A).ncard < N := by
          rw [←hN]
          refine Set.ncard_lt_ncard ⟨fun w hw => hAB _ hw,fun h => hxA ?_⟩ (Set.toFinite _)
          exact h (show z ∈ P B from hzB)
        have hA := ih' _ hlt A rfl
        have ht : SSet.Subcomplex.range
            ((∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm x) ≤ A := le_sup_right
        have hb : SSet.Subcomplex.range (SSet.yonedaEquiv.symm x) ≤
            A ⊔ SSet.Subcomplex.ofSimplex x := hrange.le.trans le_sup_right
        have sq := isPushout_attach S A m x hx hxA ht hb
        have : (∂Δ[m] : SSet.{0}).HasDimensionLT d :=
          (∂Δ[m] : SSet.{0}).hasDimensionLT_of_le m d hm
        have hbd := ih (∂Δ[m] : SSet.{0})
        have wf : singularMap (SSet.toTop.map (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).ι) ≫
              singularMap (SSet.toTop.map (SSet.Subcomplex.lift _ hb)) =
            singularMap (SSet.toTop.map (SSet.Subcomplex.lift _ ht)) ≫
              singularMap (SSet.toTop.map (SSet.Subcomplex.homOfLE
                (le_sup_left : A ≤ A ⊔ SSet.Subcomplex.ofSimplex x))) := by
          have h := congrArg (fun k => chainFunctor.map (TopCat.toSSet.map (SSet.toTop.map k))) sq.w
          simp only [Functor.map_comp] at h
          exact h.symm
        have hY := comparison_pushout _ _ _ _ sq wf (comparison_attach m _ _ _ sq wf) hbd
          (comparison_stdSimplex m) hA
        exact hsup ▸ hY
    exact comparison_of_iso (SSet.Subcomplex.topIso S) (key _ ⊤ rfl)

theorem comparison_of_finite (S : SSet.{0}) [S.Finite] : Comparison S := by
  obtain ⟨d,hd⟩ := S.hasDimensionLT_of_finite
  exact comparison_of_finite_dim d S

theorem chain_support (T : SSet.{0}) (n : ℕ) (b : (chainFunctor.obj T).X n) :
    ∃ F : Finset (T.obj (op ⦋n⦌)), ∀ (T' : SSet.{0}) (g : T' ⟶ T),
      (∀ x ∈ F, x ∈ range (g.app (op ⦋n⦌))) → b ∈ range ((chainFunctor.map g).f n) := by
  classical
  let M : Submodule ℤ ((chainFunctor.obj T).X n) :=
    { carrier := {b | ∃ F : Finset (T.obj (op ⦋n⦌)), ∀ (T' : SSet.{0}) (g : T' ⟶ T),
        (∀ x ∈ F, x ∈ range (g.app (op ⦋n⦌))) → b ∈ range ((chainFunctor.map g).f n)}
      zero_mem' := ⟨∅,fun _ g _ => ⟨0,map_zero ((chainFunctor.map g).f n).hom⟩⟩
      add_mem' := by
        rintro a b ⟨F,hF⟩ ⟨G,hG⟩
        refine ⟨F ∪ G,fun T' g h => ?_⟩
        obtain ⟨a',ha⟩ := hF T' g fun x hx => h x (Finset.mem_union_left _ hx)
        obtain ⟨b',hb⟩ := hG T' g fun x hx => h x (Finset.mem_union_right _ hx)
        exact ⟨a'+b',(map_add ((chainFunctor.map g).f n).hom a' b').trans (congrArg₂ (·+·) ha hb)⟩
      smul_mem' := by
        rintro c a ⟨F,hF⟩
        refine ⟨F,fun T' g h => ?_⟩
        obtain ⟨a',ha⟩ := hF T' g h
        exact ⟨c • a',(map_zsmul ((chainFunctor.map g).f n).hom c a').trans
          ((congrArg (c • ·) ha).trans (int_smul_eq_zsmul _ c a).symm)⟩ }
  have hgen (x : T.obj (op ⦋n⦌)) (r : ℤ) :
      (T.ιChainComplex x : ModuleCat.of ℤ ℤ ⟶ (chainFunctor.obj T).X n) r ∈ M := by
    refine ⟨{x},fun T' g h => ?_⟩
    obtain ⟨x',hx'⟩ := h x (Finset.mem_singleton_self x)
    refine ⟨(T'.ιChainComplex x' : ModuleCat.of ℤ ℤ ⟶ (chainFunctor.obj T').X n) r,?_⟩
    have e : (T'.ιChainComplex x' : ModuleCat.of ℤ ℤ ⟶ (chainFunctor.obj T').X n) ≫
        (chainFunctor.map g).f n =
        (T.ιChainComplex x : ModuleCat.of ℤ ℤ ⟶ (chainFunctor.obj T).X n) := by
      have e := SSet.ι_chainComplexMap_f T' T g (ModuleCat.of ℤ ℤ) x'
      rw [hx'] at e
      exact e
    exact ConcreteCategory.congr_hom e r
  let N : ModuleCat.{0} ℤ := ModuleCat.of ℤ M
  let q : (∐ fun _ : T.obj (op ⦋n⦌) => ModuleCat.of ℤ ℤ) ⟶ N :=
    Sigma.desc fun x => ModuleCat.ofHom (AddMonoidHom.toIntLinearMap (AddMonoidHom.codRestrict
      (T.ιChainComplex x : ModuleCat.of ℤ ℤ ⟶ (chainFunctor.obj T).X n).hom.toAddMonoidHom M (hgen x)))
  let j : N ⟶ (chainFunctor.obj T).X n := ModuleCat.ofHom (X := M) (Y := (chainFunctor.obj T).X n)
    ⟨M.subtype.toAddMonoidHom.toAddHom,fun c a =>
      (map_zsmul M.subtype.toAddMonoidHom c a).trans (int_smul_eq_zsmul _ c _).symm⟩
  have h : (show (chainFunctor.obj T).X n ⟶ N from q) ≫ j = 𝟙 _ := by
    change (q ≫ (show N ⟶ (∐ fun _ : T.obj (op ⦋n⦌) => ModuleCat.of ℤ ℤ) from j)) = 𝟙 _
    refine Sigma.hom_ext _ _ fun x => ?_
    rw [←Category.assoc,Sigma.ι_comp_desc,Category.comp_id]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun r => ?_
    rfl
  have e : j ((show (chainFunctor.obj T).X n ⟶ N from q) b) = b := ConcreteCategory.congr_hom h b
  have m : j ((show (chainFunctor.obj T).X n ⟶ N from q) b) ∈ M :=
    ((show (chainFunctor.obj T).X n ⟶ N from q) b).2
  rw [e] at m
  exact m

theorem simplicialChain_finite (S : SSet.{0}) (n : ℕ) (w : (chainFunctor.obj S).X n) :
    ∃ A₀ : S.Subcomplex, SSet.Finite (A₀ : SSet.{0}) ∧ ∀ A : S.Subcomplex, A₀ ≤ A →
      w ∈ range ((chainFunctor.map A.ι).f n) := by
  obtain ⟨F,hF⟩ := chain_support S n w
  refine ⟨⨆ x : F, SSet.Subcomplex.ofSimplex x.1,?_,fun A hA => hF _ A.ι fun x hx => ?_⟩
  · exact (SSet.finite_iSup_iff _).mpr fun _ => inferInstance
  · have h : x ∈ A.obj (op ⦋n⦌) := hA _ (by
      simp only [Subfunctor.iSup_obj,Set.mem_iUnion]
      exact ⟨⟨x,hx⟩,SSet.Subcomplex.mem_ofSimplex_obj x⟩)
    exact ⟨⟨x,h⟩,rfl⟩

theorem singularChain_compact (S : SSet.{0}) (n : ℕ)
    (b : (chainFunctor.obj (TopCat.toSSet.obj (SSet.toTop.obj S))).X n) :
    ∃ K : Set (SSet.toTop.obj S), IsCompact K ∧ ∀ A : S.Subcomplex,
      K ⊆ range (SSet.toTop.map A.ι) → b ∈ range ((singularMap (SSet.toTop.map A.ι)).f n) := by
  obtain ⟨F,hF⟩ := chain_support _ n b
  refine ⟨⋃ x ∈ F, range (TopCat.toSSetObjEquiv _ _ x),
    F.isCompact_biUnion fun x _ => isCompact_range (TopCat.toSSetObjEquiv _ _ x).continuous,
    fun A hA => hF _ (TopCat.toSSet.map (SSet.toTop.map A.ι)) fun x hx => ?_⟩
  have he : IsEmbedding (SSet.toTop.map A.ι) :=
    (Novikov.realization_mono_closedEmbedding A.ι).isEmbedding
  let c := TopCat.toSSetObjEquiv _ _ x
  have hc (t) : c t ∈ range (SSet.toTop.map A.ι) :=
    hA (mem_biUnion hx (mem_range_self t))
  let g : C(StdSimplex ℝ (Fin (n+1)), SSet.toTop.obj (A : SSet.{0})) :=
    ⟨fun t => he.toHomeomorph.symm ⟨c t,hc t⟩,
      he.toHomeomorph.symm.continuous.comp (c.continuous.subtype_mk _)⟩
  refine ⟨(TopCat.toSSetObjEquiv _ (op ⦋n⦌)).symm g,?_⟩
  apply (TopCat.toSSetObjEquiv _ (op ⦋n⦌)).injective
  refine ContinuousMap.ext fun t => ?_
  change SSet.toTop.map A.ι (he.toHomeomorph.symm ⟨c t,hc t⟩) = c t
  exact congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨c t,hc t⟩)

theorem exists_finite_subcomplex (S : SSet.{0}) (A₀ : S.Subcomplex) [SSet.Finite (A₀ : SSet.{0})]
    {K : Set (SSet.toTop.obj S)} (hK : IsCompact K) :
    ∃ A : S.Subcomplex, SSet.Finite (A : SSet.{0}) ∧ A₀ ≤ A ∧ K ⊆ range (SSet.toTop.map A.ι) := by
  let e := TopCat.homeoOfIso (Novikov.realizationModelIso S)
  obtain ⟨A₁,hA₁,h⟩ := Novikov.realizationModel_compact_finite_subcomplex S (hK.image e.continuous)
  refine ⟨A₀ ⊔ A₁,?_,le_sup_left,fun k hk => ?_⟩
  · rw [sup_eq_iSup]
    refine (SSet.finite_iSup_iff _).mpr fun i => ?_
    cases i
    · exact hA₁
    · exact inferInstanceAs (SSet.Finite (A₀ : SSet.{0}))
  · obtain ⟨y,hy⟩ := h ⟨k,hk,rfl⟩
    have h1 : SSet.toTop.map A₁.ι (Novikov.realizationFromModel (A₁ : SSet.{0}) y) = k :=
      (Novikov.realizationModel_naturality A₁.ι y).symm.trans (by
        rw [hy]
        exact e.symm_apply_apply k)
    have h2 : SSet.Subcomplex.homOfLE (le_sup_right : A₁ ≤ A₀ ⊔ A₁) ≫ (A₀ ⊔ A₁).ι = A₁.ι := rfl
    refine ⟨SSet.toTop.map (SSet.Subcomplex.homOfLE (le_sup_right : A₁ ≤ A₀ ⊔ A₁))
      (Novikov.realizationFromModel (A₁ : SSet.{0}) y),?_⟩
    refine Eq.trans ?_ h1
    rw [←h2,Functor.map_comp]
    rfl

theorem comparison (S : SSet.{0}) : Comparison S := by
  unfold Comparison
  rw [quasiIso_iff_cycles]
  intro n
  have hmono (A : S.Subcomplex) (k : ℕ) : Function.Injective ((chainFunctor.map A.ι).f k) := by
    have := mono_chainFunctor_map A.ι
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  have hmono' (A : S.Subcomplex) (k : ℕ) :
      Function.Injective ((singularMap (SSet.toTop.map A.ι)).f k) := by
    have := mono_singularMap (SSet.toTop.map A.ι)
      (Novikov.realization_mono_closedEmbedding A.ι).injective
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  have hsq (A : S.Subcomplex) (k : ℕ) (a : (chainFunctor.obj (A : SSet.{0})).X k) :
      (chainFunctor.map (realizationUnit S)).f k ((chainFunctor.map A.ι).f k a) =
        (singularMap (SSet.toTop.map A.ι)).f k
          ((chainFunctor.map (realizationUnit (A : SSet.{0}))).f k a) :=
    ConcreteCategory.congr_hom
      (congrArg (fun m => HomologicalComplex.Hom.f m k) (comparison_square A.ι)) a
  have hcomm {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} (φ : C ⟶ D) (i j : ℕ) (a : C.X i) :
      D.d i j (φ.f i a) = φ.f j (C.d i j a) :=
    ConcreteCategory.congr_hom (φ.comm i j) a
  have hcyc {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} (φ : C ⟶ D) (k : ℕ)
      (hφ : ∀ i, Function.Injective (φ.f i)) (a : C.X k) (ha : IsCycle D k (φ.f k a)) :
      IsCycle C k a := by
    refine hφ _ ((hcomm φ _ _ a).symm.trans (ha.trans (map_zero (φ.f _).hom).symm))
  have hcyc' {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} (φ : C ⟶ D) (k : ℕ) (a : C.X k)
      (ha : IsCycle C k a) : IsCycle D k (φ.f k a) := by
    unfold IsCycle at ha ⊢
    rw [hcomm,ha]
    exact map_zero (φ.f _).hom
  constructor
  · intro z hz
    obtain ⟨K,hK,hlift⟩ := singularChain_compact S n z
    have : SSet.Finite ((⊥ : S.Subcomplex) : SSet.{0}) := by
      have h : (⊥ : S.Subcomplex) = ⨆ i : Empty, (fun i => i.elim) i := (iSup_of_empty _).symm
      rw [h]
      exact (SSet.finite_iSup_iff _).mpr fun i => i.elim
    obtain ⟨A,hA,_,hKA⟩ := exists_finite_subcomplex S ⊥ hK
    obtain ⟨z',hz'⟩ := hlift A hKA
    have hc : QuasiIso (chainFunctor.map (realizationUnit (A : SSet.{0}))) :=
      comparison_of_finite (A : SSet.{0})
    obtain ⟨w,hw,b,hb⟩ := (((quasiIso_iff_cycles _).mp hc) n).1 z'
      (hcyc _ n (hmono' A) z' (hz' ▸ hz))
    refine ⟨(chainFunctor.map A.ι).f n w,hcyc' _ n w hw,
      (singularMap (SSet.toTop.map A.ι)).f (n+1) b,?_⟩
    rw [hcomm,hb,hsq,←hz']
    exact map_sub ((singularMap (SSet.toTop.map A.ι)).f n).hom _ _
  · rintro w hw ⟨b,hb⟩
    obtain ⟨A₀,hA₀,hw'⟩ := simplicialChain_finite S n w
    obtain ⟨K,hK,hlift⟩ := singularChain_compact S (n+1) b
    obtain ⟨A,hA,hle,hKA⟩ := exists_finite_subcomplex S A₀ hK
    obtain ⟨w',rfl⟩ := hw' A hle
    obtain ⟨b',rfl⟩ := hlift A hKA
    have hc : QuasiIso (chainFunctor.map (realizationUnit (A : SSet.{0}))) :=
      comparison_of_finite (A : SSet.{0})
    have hbb : (chainFunctor.obj (TopCat.toSSet.obj (SSet.toTop.obj (A : SSet.{0})))).d (n+1) n b' =
        (chainFunctor.map (realizationUnit (A : SSet.{0}))).f n w' :=
      hmono' A n ((hcomm _ _ _ b').symm.trans (hb.trans (hsq A n w')))
    obtain ⟨a,ha⟩ := (((quasiIso_iff_cycles _).mp hc) n).2 w' (hcyc _ n (hmono A) w' hw) ⟨b',hbb⟩
    exact ⟨(chainFunctor.map A.ι).f (n+1) a,(hcomm _ _ _ a).trans (congrArg _ ha)⟩

end Novikov.RealizationComparison
