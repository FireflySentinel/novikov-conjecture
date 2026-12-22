module

public import Novikov.HomotopySphere.Framed.Obstruction.Gauss
public import Novikov.HomotopySphere.Gluing
public import Novikov.SmoothStructure.Collar.Existence

@[expose] public section

noncomputable section

open Set Function Topology Bundle
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u v

open SmoothCobordism (closedModel IsSmoothOpenEmbedding)

variable {n q : ℕ} {W : Type u} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  [CompactSpace W] [ChartedSpace (ManifoldHalfSpace (n + 1)) W]
  [IsManifold (manifoldModel (n + 1)) ∞ W] {N : Type v} [TopologicalSpace N]
  [ChartedSpace (Fin n → ℝ) N] [IsManifold (closedModel n) ∞ N]

theorem exists_boundaryDatum (D : GaussDatum (manifoldModel (n + 1)) W 2 q) (ι : N → W)
    (hι : ContMDiff (closedModel n) (manifoldModel (n + 1)) ∞ ι)
    (hd : ∀ x, Injective (mfderiv (closedModel n) (manifoldModel (n + 1)) ι x))
    (hb : ∀ x, ι x ∈ (manifoldModel (n + 1)).boundary W) :
    ∃ D' : GaussDatum (closedModel n) N 3 q, ∀ x u, D'.toFun x u ∈ range (D.toFun (ι x)) := by
  rcases isEmpty_or_nonempty N with h | ⟨⟨x₀⟩⟩
  · exact ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x,
      continuous_of_const fun p => isEmptyElim p.1.proj⟩, fun x => isEmptyElim x⟩
  have : TopologicalSpace.MetrizableSpace W := TopologicalSpace.metrizableSpace_of_t3_secondCountable W
  obtain ⟨c, hc, hc0⟩ := Novikov.Collaring.exists_boundary_collar (n := n) (M := W)
  have : Nonempty ((manifoldModel (n + 1)).boundary W × EuclideanHalfSpace 1) :=
    ⟨(⟨ι x₀, hb x₀⟩, 0)⟩
  obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse hc
  set κ : N → (manifoldModel (n + 1)).boundary W := fun x => (g (ι x)).1 with hκ
  have hgι : ∀ x, g (ι x) = (⟨ι x, hb x⟩, 0) := fun x => by
    have h := hg (⟨ι x, hb x⟩, 0)
    rwa [hc0] at h
  have hcκ : ∀ x, c (κ x, 0) = ι x := fun x => by
    have h : κ x = ⟨ι x, hb x⟩ := congrArg Prod.fst (hgι x)
    rw [h, hc0]
  have hκs : ContMDiff (closedModel n) (closedModel n) ∞ κ := fun x => by
    have h := hgs (⟨ι x, hb x⟩, 0)
    rw [hc0] at h
    exact contMDiffAt_fst.comp x (h.comp x (hι x))
  set σ : N → (manifoldModel (n + 1)).boundary W × EuclideanHalfSpace 1 := fun x => (κ x, 0) with hσ
  have hσs : ContMDiff (closedModel n) ((closedModel n).prod (𝓡∂ 1)) ∞ σ :=
    hκs.prodMk contMDiff_const
  have hcs : ContMDiff ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞ c :=
    hc.isLocalDiffeomorph.contMDiff
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he
  set e' : TangentSpace (𝓡∂ 1) (0 : EuclideanHalfSpace 1) := e with he'
  set ν : N → (Fin (n + 1) → ℝ) := fun x =>
    mfderiv ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c (σ x)
      ((0 : Fin n → ℝ), e) with hν
  have hνc : Continuous fun x => (⟨ι x, ν x⟩ : TangentBundle (manifoldModel (n + 1)) W) := by
    have h₁ : Continuous fun x => (⟨κ x, 0⟩ : TangentBundle (closedModel n)
        ((manifoldModel (n + 1)).boundary W)) :=
      (Bundle.contMDiff_zeroSection ℝ
        (TangentSpace (closedModel n) : (manifoldModel (n + 1)).boundary W → Type _)
        (IB := closedModel n) (n := ∞)).continuous.comp hκs.continuous
    have h₂ := (contMDiff_equivTangentBundleProd_symm (I := closedModel n) (I' := 𝓡∂ 1)
      (M := (manifoldModel (n + 1)).boundary W) (M' := EuclideanHalfSpace 1)
      (n := ∞)).continuous.comp (h₁.prodMk (continuous_const
        (y := (⟨0, e'⟩ : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)))))
    have h₃ := (hcs.continuous_tangentMap (mod_cast le_top)).comp h₂
    refine h₃.congr fun x => ?_
    exact TotalSpace.ext (hcκ x) HEq.rfl
  have htm : Continuous fun p : TangentBundle (closedModel n) N =>
      (tangentMap (closedModel n) (manifoldModel (n + 1)) ι p) :=
    hι.continuous_tangentMap (mod_cast le_top)
  set d : N → (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := fun x =>
    mfderiv (closedModel n) (manifoldModel (n + 1)) ι x with hdd
  set A : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj i.succ with hA
  set L : N → ((Fin n → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ((Fin (n + 1) → ℝ) × (Fin 2 → ℝ)) := fun x =>
    ((d x).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin 3 → ℝ)) +
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin 3 → ℝ))).smulRight (ν x)).prod
      (A.comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin 3 → ℝ))) with hL
  have hLi : ∀ x, Injective (L x) := by
    intro x
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨a, w⟩ := a
    have h1 : d x a + w 0 • ν x = 0 := congrArg Prod.fst ha
    have h2 : A w = 0 := congrArg Prod.snd ha
    set dk : Fin n → ℝ := mfderiv (closedModel n) (closedModel n) κ x a with hdk
    set Dc : ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      (hc.isLocalDiffeomorph (σ x)).mfderivToContinuousLinearEquiv (by simp) with hDc
    have hcomp : d x a = Dc (dk, 0) := by
      have e1 : ι = c ∘ σ := funext fun y => (hcκ y).symm
      have e2 := mfderiv_comp (I' := (closedModel n).prod (𝓡∂ 1)) x
        ((hcs (σ x)).mdifferentiableAt (by simp)) ((hσs x).mdifferentiableAt (by simp))
      rw [← e1] at e2
      have e3 := mfderiv_prodMk ((hκs x).mdifferentiableAt (by simp))
        (mdifferentiableAt_const (I := closedModel n) (I' := 𝓡∂ 1)
          (c := (0 : EuclideanHalfSpace 1)) (x := x))
      rw [mfderiv_const] at e3
      exact (DFunLike.congr_fun e2 a).trans
        (congrArg (mfderiv ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c (σ x))
          (DFunLike.congr_fun e3 a))
    have hνD : ν x = Dc (0, e) := rfl
    have h3 : Dc (dk, w 0 • e) = 0 := by
      have e4 : ((dk, w 0 • e) : (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) =
          (dk, 0) + w 0 • ((0 : Fin n → ℝ), e) := by
        rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add]
      rw [e4, map_add, map_smul, ← hcomp, ← hνD]
      exact h1
    have h4 := Dc.injective (h3.trans (map_zero Dc).symm)
    have h5 : w 0 • e = 0 := congrArg Prod.snd h4
    have hw0 : w 0 = 0 := (smul_eq_zero.1 h5).resolve_right fun h => by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h
      simp [show e = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from rfl] at this
    have ha0 : a = 0 := by
      refine hd x (Eq.trans ?_ (map_zero _).symm)
      change d x a = 0
      rwa [hw0, zero_smul, add_zero] at h1
    refine Prod.ext ha0 (funext fun i => ?_)
    refine Fin.cases hw0 (fun j => ?_) i
    exact congrFun h2 j
  refine ⟨⟨fun x => (D.toFun (ι x)).comp (L x), fun x => (D.injective _).comp (hLi x), ?_⟩,
    fun x z => ⟨L x z, rfl⟩⟩
  have h₁ : Continuous fun p : TangentBundle (closedModel n) N × (Fin 3 → ℝ) =>
      (D.toFun (ι p.1.proj)) (d p.1.proj p.1.2, A p.2) :=
    D.continuous_toFun.comp ((htm.comp continuous_fst).prodMk (A.continuous.comp continuous_snd))
  have h₂ : Continuous fun p : TangentBundle (closedModel n) N × (Fin 3 → ℝ) =>
      (D.toFun (ι p.1.proj)) (ν p.1.proj, 0) :=
    D.continuous_toFun.comp ((hνc.comp ((FiberBundle.continuous_proj (Fin n → ℝ)
      (TangentSpace (closedModel n) : N → Type _)).comp continuous_fst)).prodMk continuous_const)
  have h₃ : Continuous fun p : TangentBundle (closedModel n) N × (Fin 3 → ℝ) => p.2 0 :=
    (continuous_apply 0).comp continuous_snd
  refine (h₁.add (h₃.smul h₂)).congr fun p => ?_
  change (D.toFun (ι p.1.proj)) (d p.1.proj p.1.2, A p.2) +
      p.2 0 • (D.toFun (ι p.1.proj)) (ν p.1.proj, 0) =
    (D.toFun (ι p.1.proj)) (d p.1.proj p.1.2 + p.2 0 • ν p.1.proj, A p.2)
  rw [← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]

theorem exists_boundaryDatum_isNormal {k e : ℕ} (D : GaussDatum (manifoldModel (n + 1)) W 2 q)
    (ι : N → W) (hι : ContMDiff (closedModel n) (manifoldModel (n + 1)) ∞ ι)
    (hd : ∀ x, Injective (mfderiv (closedModel n) (manifoldModel (n + 1)) ι x))
    (hb : ∀ x, ι x ∈ (manifoldModel (n + 1)).boundary W) (γ : W → OrientedPlane (q + e) k)
    (hγ : IsNormalGaussMap (D.stabilize e) γ) :
    ∃ D' : GaussDatum (closedModel n) N 3 q, IsNormalGaussMap (D'.stabilize e) (γ ∘ ι) := by
  obtain ⟨D', h⟩ := exists_boundaryDatum D ι hι hd hb
  refine ⟨D', fun x z => ?_⟩
  obtain ⟨y, hy⟩ := h x z
  have e : (D'.stabilize e).toFun x z = (D.stabilize e).toFun (ι x) y := by
    change appendEquiv q e (D'.toFun x z, 0) = appendEquiv q e (D.toFun (ι x) y, 0)
    rw [hy]
  rw [e]
  exact hγ (ι x) y

end Novikov.HomotopySphere
