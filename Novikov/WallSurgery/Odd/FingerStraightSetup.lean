module

public import Novikov.WallSurgery.Odd.FingerStraightPath
public import Novikov.WallSurgery.Odd.FingerStraightGerm
public import Novikov.WallSurgery.Odd.Relations

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology MulOpposite
open Novikov.SmoothCobordism (HandleSphere CompactManifold)
open Novikov.SmoothCobordism.Slide
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation)
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

theorem continuous_tangentMap_slice {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I₁ : ModelWithCorners ℝ E H} {I₂ : ModelWithCorners ℝ E' H'} {X M : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I₁ ∞ X] [TopologicalSpace M]
    [ChartedSpace H' M] [IsManifold I₂ ∞ M] {G : I × X → M}
    (hG : ContMDiff ((𝓡∂ 1).prod I₁) I₂ ∞ G) :
    Continuous fun q : I × TangentBundle I₁ X =>
      tangentMap I₁ I₂ (fun x => G (q.1,x)) q.2 := by
  have h1 := hG.continuous_tangentMap (by simp)
  have h2 : Continuous fun q : I × TangentBundle I₁ X =>
      (equivTangentBundleProd (𝓡∂ 1) I I₁ X).symm
        (Bundle.zeroSection (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1)) q.1,q.2) :=
    (contMDiff_equivTangentBundleProd_symm («I» := 𝓡∂ 1) (M := unitInterval) (H := EuclideanHalfSpace 1)
      (I' := I₁) (M' := X)
      (n := (0 : ℕ∞ω))).continuous.comp (((Bundle.contMDiff_zeroSection (n := (0 : ℕ∞ω)) ℝ
        (TangentSpace (𝓡∂ 1) (M := unitInterval)) (IB := 𝓡∂ 1)).continuous.comp continuous_fst).prodMk continuous_snd)
  refine (h1.comp h2).congr fun q => ?_
  have hi : MDifferentiableAt I₁ ((𝓡∂ 1).prod I₁) (fun x : X => (q.1,x)) q.2.proj :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h3 := tangentMap_comp_at («I» := I₁) (I' := (𝓡∂ 1).prod I₁) (I'' := I₂)
    (g := G) (f := fun x : X => (q.1,x)) q.2 (hG.mdifferentiableAt (by simp)) hi
  refine Eq.trans ?_ h3.symm
  change tangentMap ((𝓡∂ 1).prod I₁) I₂ G _ = tangentMap ((𝓡∂ 1).prod I₁) I₂ G _
  refine congrArg (tangentMap ((𝓡∂ 1).prod I₁) I₂ G) ?_
  rw [tangentMap,mfderiv_prod_right]
  rfl

theorem bijective_mfderiv_of_inverse {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I₁ : ModelWithCorners ℝ E H} {I₂ : ModelWithCorners ℝ E' H'} {X M : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace M] [ChartedSpace H' M]
    {f : X → M} {g : M → X} (hf : ContMDiff I₁ I₂ ∞ f) (hg : ContMDiff I₂ I₁ ∞ g)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) (x : X) :
    Bijective (mfderiv I₁ I₂ f x) := by
  have h1 := mfderiv_comp x (hg.mdifferentiableAt (by simp) : MDifferentiableAt I₂ I₁ g (f x))
    (hf.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (f x) (hf.mdifferentiableAt (by simp) :
    MDifferentiableAt I₁ I₂ f (g (f x))) (hg.mdifferentiableAt (by simp))
  rw [show g ∘ f = id from funext hl,mfderiv_id] at h1
  rw [show f ∘ g = id from funext hr,mfderiv_id] at h2
  constructor
  · intro a b hab
    have e (v) := DFunLike.congr_fun h1 v
    exact (e a).trans ((congrArg (mfderiv I₂ I₁ g (f x)) hab).trans (e b).symm)
  · intro v
    have e := DFunLike.congr_fun h2 v
    have h3 : ∀ z, z = x → ∀ u, ∃ a, mfderiv I₁ I₂ f z a = mfderiv I₁ I₂ f z u :=
      fun z _ u => ⟨u,rfl⟩
    rw [hl] at e
    exact ⟨_,e.symm⟩

theorem exists_capSphere_eq {k : ℕ} (s : HandleSphere (k+1)) :
    ∃ (b : Bool) (x : EuclideanSpace ℝ (Fin k)), capSphere' b x = s := by
  have h (b : Bool) (hb : lastCoord k (capSign k b (s : EuclideanSpace ℝ (Fin (k+1)))) < 1) :
      ∃ (b : Bool) (x : EuclideanSpace ℝ (Fin k)), capSphere' b x = s := by
    have hm : (s,(0 : EuclideanSpace ℝ (Fin (k+1)))) ∈ capDomain (d := k) (m := k) b := hb
    exact ⟨b,(capCoord (d := k) (m := k) b (s,0)).1,congrArg Prod.fst (capPar_capCoord hm)⟩
  by_cases hs : lastCoord k (s : EuclideanSpace ℝ (Fin (k+1))) < 1
  · exact h false hs
  · refine h true ?_
    rw [lastCoord_capSign_true]
    linarith [not_lt.mp hs]

theorem capSphere_false_ne_true {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    capSphere' false x ≠ capSphere' true (0 : EuclideanSpace ℝ (Fin k)) := fun h => by
  have h1 : lastCoord k (capSign k false (capSphere' false x : EuclideanSpace ℝ (Fin (k+1)))) < 1 :=
    capPar_mem_capDomain (m := k) false (x,0)
  have h2 : lastCoord k (capSphere' true (0 : EuclideanSpace ℝ (Fin k)) :
      EuclideanSpace ℝ (Fin (k+1))) = 1 := by
    change lastCoord k (capSign k true (stereo k 1 0)) = 1
    rw [lastCoord_capSign_true,lastCoord_stereo,norm_zero]
    norm_num
  rw [lastCoord_capSign_false,h,h2] at h1
  exact lt_irrefl _ h1

theorem exists_coverIsotopy {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]
    {U : UniversalCover π Y} {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (m+1)) M] [IsManifold (manifoldModel (m+1)) ∞ M] [T2Space M]
    (φ : C(M, Y))
    (F : Isotopy (ManifoldInterior (manifoldModel (m+1)) M)
      (ManifoldInterior (manifoldModel (m+1)) M))
    (hFs : F.IsSmooth
      (DiffStructure.ofChartedSpace 𝓘(ℝ, Fin (m+1) → ℝ)
        (ManifoldInterior (manifoldModel (m+1)) M))
      (DiffStructure.ofChartedSpace 𝓘(ℝ, Fin (m+1) → ℝ)
        (ManifoldInterior (manifoldModel (m+1)) M)))
    (hF0 : F.slice 0 = Homeomorph.refl _) (hFc : IsCompact F.support) :
    ∃ (H : Isotopy M M) (Γ : C(I × Cover U φ, Cover U φ)),
      (∀ t, ContMDiff (manifoldModel (m+1)) (manifoldModel (m+1)) ∞ (H.slice t) ∧
        ContMDiff (manifoldModel (m+1)) (manifoldModel (m+1)) ∞ (H.slice t).symm) ∧
      ContMDiff ((𝓡∂ 1).prod (manifoldModel (m+1))) (manifoldModel (m+1)) ∞
        (fun q : I × M => H.slice q.1 q.2) ∧
      (∀ x, H.slice 0 x = x) ∧ (∀ t y, H.slice t y.val = (F.slice t y).val) ∧
      (∀ t x, x ∉ ManifoldInterior.val '' F.support → H.slice t x = x) ∧
      (∀ t x, (manifoldModel (m+1)).IsInteriorPoint x →
        (manifoldModel (m+1)).IsInteriorPoint (H.slice t x)) ∧
      (∀ t y, (Γ (t,y)).1.1 = H.slice t y.1.1) ∧ (∀ y, Γ (0,y) = y) ∧
      ∀ t (g : π) y, Γ (t,g • y) = g • Γ (t,y) := by
  obtain ⟨H,hHs,hH0,hHi,hHv⟩ := exists_isotopy_extend («I» := manifoldModel (m+1)) (M := M)
    F hFs hF0 hFc
  have joint : ContMDiff ((𝓡∂ 1).prod (manifoldModel (m+1))) (manifoldModel (m+1)) ∞
      (fun q : I × M => H.slice q.1 q.2) := contMDiff_snd.comp (H.contMDiff_of_isSmooth hHs).1
  obtain ⟨Γ,hΓb,hΓ0,hΓg⟩ := exists_lift_isotopy (U := U) φ (fun t x => H.slice t x)
    joint.continuous (fun x => by rw [hH0]; rfl)
  refine ⟨H,Γ,fun t => H.contMDiff_slice hHs t,joint,fun x => by rw [hH0]; rfl,hHv,
    fun t x hx => ?_,fun t x h => ?_,hΓb,hΓ0,hΓg⟩
  · by_cases h : x ∈ (manifoldModel (m+1)).interior M
    · have hy : ManifoldInterior.mk x h ∉ F.support := fun hy => hx ⟨_,hy,rfl⟩
      have h2 : F.slice t (ManifoldInterior.mk x h) = ManifoldInterior.mk x h := by
        by_contra hne
        refine hy (subset_closure ⟨t,?_⟩)
        rw [hF0]
        exact hne
      exact (hHv t (ManifoldInterior.mk x h)).trans (congrArg ManifoldInterior.val h2)
    · by_contra hne
      refine h (hHi (subset_closure ⟨t,?_⟩))
      rw [hH0]
      exact hne
  · have e := hHv t (ManifoldInterior.mk x h)
    change H.slice t x = _ at e
    rw [e]
    exact ManifoldInterior.val_mem _

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "w" => (1 : π →* ℤˣ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

theorem isFramedTube_lift_isotopy {χ : π →* ℤˣ} (P : DegreeOneNormalMap.{u} χ U A ξ k z)
    (s : FramedTube U P.map k)
    (hs : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) s)
    (H : Isotopy P.manifold P.manifold) (Γ : C(I × Cover U P.map, Cover U P.map))
    (hHs : ∀ t, ContMDiff (manifoldModel (2*k+1)) (manifoldModel (2*k+1)) ∞ (H.slice t) ∧
      ContMDiff (manifoldModel (2*k+1)) (manifoldModel (2*k+1)) ∞ (H.slice t).symm)
    (hJ : ContMDiff ((𝓡∂ 1).prod (manifoldModel (2*k+1))) (manifoldModel (2*k+1)) ∞
      (fun q : I × P.manifold => H.slice q.1 q.2))
    (hi : ∀ t x, (manifoldModel (2*k+1)).IsInteriorPoint x →
      (manifoldModel (2*k+1)).IsInteriorPoint (H.slice t x))
    (hΓb : ∀ t y, (Γ (t,y)).1.1 = H.slice t y.1.1) (hΓ0 : ∀ y, Γ (0,y) = y)
    (s' : FramedTube U P.map k) (hs' : ∀ p, s' p = Γ (1,s p)) :
    IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) s' := by
  have hsm : ContMDiff (tubeModel (k+1) k) (manifoldModel (2*k+1)) ∞ fun p => (s p).1.1 :=
    hs.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  have ht (p) : (s' p).1.1 = H.slice 1 (s p).1.1 := by
    rw [hs']
    exact hΓb 1 (s p)
  refine isFramedTube_of_regularHomotopy P.framing P.degreeOne.orientation (oddCoordinates k)
    s s' hs (fun t p => H.slice t (s p).1.1)
    (fun t => (hHs t).1.comp hsm) (fun t p => ?_)
    (continuous_tangentMap_slice (hJ.comp (contMDiff_fst.prodMk (hsm.comp contMDiff_snd))))
    ⟨fun q => Γ (q.1,s q.2),Γ.continuous.comp
      (continuous_fst.prodMk (s.continuous.comp continuous_snd))⟩
    (fun t p => hΓb t (s p)) (fun p => hΓ0 (s p)) (fun p => (hs' p).symm) ?_
    (fun t p => hi t _ (hs.isInteriorPoint p))
  · have h1 := mfderiv_comp p (((hHs t).1.mdifferentiableAt (by simp)) :
        MDifferentiableAt (manifoldModel (2*k+1)) (manifoldModel (2*k+1)) (H.slice t)
          (s p).1.1) (hsm.mdifferentiableAt (by simp))
    change Bijective (mfderiv (tubeModel (k+1) k) (manifoldModel (2*k+1))
      (H.slice t ∘ fun p => (s p).1.1) p)
    rw [h1]
    exact (bijective_mfderiv_of_inverse (hHs t).1 (hHs t).2 (H.slice t).symm_apply_apply
      (H.slice t).apply_symm_apply _).comp
      (hs.isSmoothOpenEmbedding.isLocalDiffeomorph p
        |>.mfderivToContinuousLinearEquiv (by simp)).bijective
  · have e : (fun p => (s' p).1.1) = H.slice 1 ∘ fun p => (s p).1.1 := funext ht
    rw [e]
    exact (H.slice 1).isOpenEmbedding.comp hs.isSmoothOpenEmbedding.isOpenEmbedding

theorem isFramedTube_fibreShift (P : DegreeOneNormalMap.{u} w U A ξ k z)
    (s : FramedTube U P.map k)
    (hs : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) s)
    (t₀ : F₁) (s' : FramedTube U P.map k) (hs' : ∀ p, s' p = s (p.1,p.2 + t₀)) :
    IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) s' := by
  have hsm : ContMDiff (tubeModel (k+1) k) (manifoldModel (2*k+1)) ∞ fun p => (s p).1.1 :=
    hs.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  have hshift (c : F₁) : ContMDiff (tubeModel (k+1) k) (tubeModel (k+1) k) ∞
      fun p : HandleSphere (k+1) × F₁ => (p.1,p.2 + c) :=
    contMDiff_fst.prodMk ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd)
  let move : C(I × (HandleSphere (k+1) × F₁), HandleSphere (k+1) × F₁) :=
    ⟨fun q => (q.2.1,q.2.2 + (q.1:ℝ) • t₀),(continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))⟩
  have hmove : ContMDiff ((𝓡∂ 1).prod (tubeModel (k+1) k)) (tubeModel (k+1) k) ∞ move := by
    have h1 : ContMDiff ((𝓡∂ 1).prod (tubeModel (k+1) k)) 𝓘(ℝ, F₁) ∞
        fun q : I × (HandleSphere (k+1) × F₁) => q.2.2 :=
      contMDiff_snd.comp contMDiff_snd
    have h2 : ContMDiff ((𝓡∂ 1).prod (tubeModel (k+1) k)) 𝓘(ℝ, F₁) ∞
        fun q : I × (HandleSphere (k+1) × F₁) => (q.1:ℝ) • t₀ :=
      (contDiff_id.smul contDiff_const).contMDiff.comp
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst)
    have h3 : ContMDiff ((𝓡∂ 1).prod (tubeModel (k+1) k)) 𝓘(ℝ, F₁) ∞
        fun q : I × (HandleSphere (k+1) × F₁) => q.2.2 + (q.1:ℝ) • t₀ :=
      ((contDiff_fst.add contDiff_snd).contMDiff (n := ∞)).comp (h1.prodMk_space h2)
    exact (contMDiff_fst.comp contMDiff_snd).prodMk h3
  have hslice (t : I) (p : HandleSphere (k+1) × F₁) : Bijective
      (mfderiv (tubeModel (k+1) k) (manifoldModel (2*k+1))
        (fun p => (s (p.1,p.2 + (t:ℝ) • t₀)).1.1) p) := by
    have h1 := mfderiv_comp p ((hsm.mdifferentiableAt (by simp)) :
        MDifferentiableAt (tubeModel (k+1) k) (manifoldModel (2*k+1)) (fun p => (s p).1.1)
          (p.1,p.2 + (t:ℝ) • t₀))
      ((hshift ((t:ℝ) • t₀)).mdifferentiableAt (by simp))
    change Bijective (mfderiv (tubeModel (k+1) k) (manifoldModel (2*k+1))
      ((fun p => (s p).1.1) ∘ fun p : HandleSphere (k+1) × F₁ => (p.1,p.2 + (t:ℝ) • t₀)) p)
    rw [h1]
    refine (hs.isSmoothOpenEmbedding.isLocalDiffeomorph _
      |>.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (bijective_mfderiv_of_inverse (hshift ((t:ℝ) • t₀)) (hshift (-((t:ℝ) • t₀)))
        (fun x => Prod.ext rfl (add_neg_cancel_right _ _))
        (fun x => Prod.ext rfl (neg_add_cancel_right _ _)) p)
  refine isFramedTube_of_regularHomotopy P.framing P.degreeOne.orientation (oddCoordinates k)
    s s' hs (fun t p => (s (p.1,p.2 + (t:ℝ) • t₀)).1.1)
    (fun t => hsm.comp (hshift _)) hslice (continuous_tangentMap_slice (hsm.comp hmove))
    (s.comp move) (fun _ _ => rfl) (fun p => ?_) (fun p => ?_) ?_
    (fun _ _ => hs.isInteriorPoint _)
  · change s (p.1,p.2 + ((0:I):ℝ) • t₀) = s p
    rw [Set.Icc.coe_zero,zero_smul,add_zero]
  · change s (p.1,p.2 + ((1:I):ℝ) • t₀) = s' p
    rw [Set.Icc.coe_one,one_smul,hs']
  · have e : (fun p => (s' p).1.1) = (fun p => (s p).1.1) ∘
        ((Homeomorph.refl (HandleSphere (k+1))).prodCongr (Homeomorph.addRight t₀)) :=
      funext fun p => by rw [hs']; rfl
    rw [e]
    exact hs.isSmoothOpenEmbedding.isOpenEmbedding.comp (Homeomorph.isOpenEmbedding _)


end Novikov.WallSurgery.Odd
