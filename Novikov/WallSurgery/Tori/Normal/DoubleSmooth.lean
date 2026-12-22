module

public import Novikov.WallSurgery.Tori.Normal.DoubleClass
public import Novikov.WallSurgery.Tori.Normal.TangentFrames
public import Novikov.WallSurgery.Tori.Normal.Orientation

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (glueInl glueInr glueInl_eq_glueInr
  isOpenEmbedding_glueInl isOpenEmbedding_glueInr contMDiffAt_interval normalizeTo
  norm_smul_normalizeTo contMDiffAt_normalizeTo liftTo contMDiffAt_liftTo eventually_liftTo)

variable {k n r m K : ℕ}

def sphereAmbient (z : SphereProduct k n) : EuclideanSpace ℝ (Fin (k+1)) := z.2

def sphereDeriv (z : SphereProduct k n) :
    (Fin (k + n) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (k+1)) :=
  mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k+1))) sphereAmbient z

def torusDeriv (z : SphereProduct k n) : (Fin (k + n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin n → ℝ)
    (fun z' : SphereProduct k n => torusBaseChart (torusBase z.1) z'.1) z

theorem contMDiff_sphereAmbient : ContMDiff 𝓘(ℝ, Fin (k + n) → ℝ)
    𝓘(ℝ, EuclideanSpace ℝ (Fin (k+1))) ∞ (sphereAmbient (k := k) (n := n)) := fun z =>
  (contMDiffAt_sphereProduct_coords z (torusBase z.1) (mem_torusBaseChart_source z.1)).2

theorem torusDeriv_eq {z : SphereProduct k n} (a : Fin n → ℝ)
    (ha : z.1 ∈ (torusBaseChart a).source) :
    torusDeriv z = mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (fun z' : SphereProduct k n => torusBaseChart a z'.1) z := by
  set b := torusBase z.1 with hb
  have mb : z.1 ∈ (torusBaseChart b).source := mem_torusBaseChart_source z.1
  have w : torusMk (torusBaseChart a z.1) ∈ (torusBaseChart b).source := by
    rw [torusMk_torusBaseChart a ha]
    exact mb
  obtain ⟨v, hv⟩ := exists_torusBaseChart_torusMk b _ w
  have sm := (contMDiffAt_sphereProduct_coords (k := k) z a ha).1
  have e : (fun z' : SphereProduct k n => torusBaseChart b z'.1) =ᶠ[𝓝 z]
      fun z' => torusBaseChart a z'.1 + v := by
    have o : ∀ᶠ z' : SphereProduct k n in 𝓝 z, z'.1 ∈ (torusBaseChart a).source :=
      continuous_fst.continuousAt.preimage_mem_nhds ((torusBaseChart a).open_source.mem_nhds ha)
    filter_upwards [o, sm.continuousAt.eventually hv] with z' h1 h2
    rw [← h2, torusMk_torusBaseChart a h1]
  unfold torusDeriv
  rw [← hb, e.mfderiv_eq]
  have t : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (fun w => w + v)
      (torusBaseChart a z.1) :=
    (differentiableAt_id.add_const v).mdifferentiableAt
  have c := mfderiv_comp z t (sm.mdifferentiableAt (by simp))
  refine c.trans ?_
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  exact ContinuousLinearMap.id_comp _

theorem isManifold_tangent_injective (z : SphereProduct k n) (v : Fin (k + n) → ℝ)
    (hs : sphereDeriv z v = 0) (ht : torusDeriv z v = 0) : v = 0 := by
  set a := torusBase z.1 with ha
  set b := stereoSign z.2 with hb
  set C := sphereProductChart (k := k) a b with hC
  have mem : z ∈ C.source := ⟨mem_torusBaseChart_source z.1, mem_poleChart_source z.2⟩
  have hCa : C ∈ atlas (Fin (k + n) → ℝ) (SphereProduct k n) := mem_range_self z
  have Cs : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ C z :=
    contMDiffAt_extChartAt (I := 𝓘(ℝ, Fin (k + n) → ℝ)) (x := z)
  set e := sphereProductEquiv k n with he
  set R : (Fin n → ℝ) × EuclideanSpace ℝ (Fin (k+1)) → (Fin (k + n) → ℝ) := fun p =>
    e (p.1, stereoCoord b p.2) with hR
  set S : SphereProduct k n → (Fin n → ℝ) × EuclideanSpace ℝ (Fin (k+1)) := fun z' =>
    (torusBaseChart a z'.1, sphereAmbient z') with hS
  have RS : R ∘ S = C := rfl
  have pole : 1 + poleSign b * (sphereAmbient z) (Fin.last k) ≠ 0 := mem_poleChart_source z.2
  have Rd : DifferentiableAt ℝ R (S z) := by
    have c : ContDiffAt ℝ ∞ (stereoCoord (k := k) b) (S z).2 := contDiffAt_stereoCoord b pole
    exact e.differentiableAt.comp (S z) (differentiableAt_fst.prodMk
      ((c.differentiableAt (by simp)).comp (S z) differentiableAt_snd))
  have t := (contMDiffAt_sphereProduct_coords (k := k) z a (mem_torusBaseChart_source z.1)).1
  have s := contMDiff_sphereAmbient (k := k) (n := n) z
  have Sd : HasMFDerivAt 𝓘(ℝ, Fin (k + n) → ℝ)
      𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin (k+1))) S z
      ((torusDeriv z).prod (sphereDeriv z)) := by
    have h1 := (t.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (s.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h1.prodMk h2
  have d := Rd.hasFDerivAt.hasMFDerivAt.comp z Sd
  rw [RS] at d
  have zero : mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) C z v = 0 := by
    rw [d.mfderiv]
    change fderiv ℝ R (S z) (torusDeriv z v, sphereDeriv z v) = 0
    rw [ht, hs]
    exact map_zero _
  have m : C ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (SphereProduct k n) :=
    IsManifold.subset_maximalAtlas hCa
  have back : C.symm ∘ C =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem (C.open_source.mem_nhds mem) fun y hy => C.left_inv hy
  have sd : MDifferentiableAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) C.symm (C z) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas m).contMDiffAt
      (C.open_target.mem_nhds (C.map_source mem))).mdifferentiableAt (by simp)
  have c := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + n) → ℝ)) z sd (Cs.mdifferentiableAt (by simp))
  rw [back.mfderiv_eq, mfderiv_id] at c
  have h := DFunLike.congr_fun c v
  change v = mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) C.symm (C z)
    (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) C z v) at h
  rw [h, zero]
  exact map_zero _

theorem continuousOn_sphereDeriv {U : Set (Fin (k + n) → ℝ)} (hU : IsOpen U)
    {ψ : (Fin (k + n) → ℝ) → SphereProduct k n}
    (hψ : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ ψ U)
    (v : Fin (k + n) → ℝ) :
    ContinuousOn (fun u => sphereDeriv (ψ u)
      (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ψ u v)) U := by
  have s : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k+1))) ∞
      (sphereAmbient ∘ ψ) U := contMDiff_sphereAmbient.comp_contMDiffOn hψ
  have c : ContDiffOn ℝ ∞ (sphereAmbient ∘ ψ) U := contMDiffOn_iff_contDiffOn.1 s
  have d : ContinuousOn (fun u => fderiv ℝ (sphereAmbient ∘ ψ) u v) U :=
    (c.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  refine d.congr fun u hu => ?_
  have m : MDifferentiableAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ψ u :=
    (hψ.contMDiffAt (hU.mem_nhds hu)).mdifferentiableAt (by simp)
  have h := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + n) → ℝ)) u
    (contMDiff_sphereAmbient.mdifferentiableAt (by simp)) m
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

theorem continuousOn_torusDeriv {U : Set (Fin (k + n) → ℝ)} (hU : IsOpen U)
    {ψ : (Fin (k + n) → ℝ) → SphereProduct k n}
    (hψ : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ ψ U)
    (v : Fin (k + n) → ℝ) :
    ContinuousOn (fun u => torusDeriv (ψ u)
      (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ψ u v)) U := by
  intro u₀ hu₀
  refine ContinuousAt.continuousWithinAt ?_
  set a := torusBase (ψ u₀).1 with ha
  have ψc : ContinuousAt ψ u₀ := (hψ.contMDiffAt (hU.mem_nhds hu₀)).continuousAt
  have near : ∀ᶠ u in 𝓝 u₀, u ∈ U ∧ (ψ u).1 ∈ (torusBaseChart a).source := by
    refine (hU.eventually_mem hu₀).and ?_
    exact (continuous_fst.continuousAt.comp ψc).preimage_mem_nhds
      ((torusBaseChart a).open_source.mem_nhds (mem_torusBaseChart_source (ψ u₀).1))
  obtain ⟨V, hV, Vo, u₀V⟩ := _root_.eventually_nhds_iff.1 near
  set f : (Fin (k + n) → ℝ) → (Fin n → ℝ) := fun u => torusBaseChart a (ψ u).1 with hf
  have s : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ f V := fun u hu =>
    ((contMDiffAt_sphereProduct_coords (ψ u) a (hV u hu).2).1.comp u
      (hψ.contMDiffAt (hU.mem_nhds (hV u hu).1))).contMDiffWithinAt
  have c : ContDiffOn ℝ ∞ f V := contMDiffOn_iff_contDiffOn.1 s
  have d : ContinuousOn (fun u => fderiv ℝ f u v) V :=
    (c.continuousOn_fderiv_of_isOpen Vo (by simp)).clm_apply continuousOn_const
  refine (d.continuousAt (Vo.mem_nhds u₀V)).congr ?_
  filter_upwards [Vo.mem_nhds u₀V] with u hu
  have m : MDifferentiableAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ψ u :=
    (hψ.contMDiffAt (hU.mem_nhds (hV u hu).1)).mdifferentiableAt (by simp)
  have h := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + n) → ℝ)) u
    ((contMDiffAt_sphereProduct_coords (ψ u) a (hV u hu).2).1.mdifferentiableAt (by simp)) m
  rw [mfderiv_eq_fderiv] at h
  rw [torusDeriv_eq a (hV u hu).2]
  exact DFunLike.congr_fun h v

end Novikov.WallSurgery.Tori
