module

public import Novikov.TransverseAdHurewicz
public import Novikov.BorelTransverseSlant
public import Novikov.CollapseHurewicz
public import Novikov.CollapseMap
public import Novikov.GaussMapSignature
public import Novikov.TransverseAdBoundaryExtension
public import Novikov.TransverseAdStabilize
public import Novikov.DeltaSingularComparison

@[expose] public section

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis
  OAI.Topology.HomotopyGroup
open scoped ContDiff Topology Simplicial Classical Manifold

namespace Novikov

attribute [local instance] ClosedOrientedManifold.charts

open RationalStableSemiSimplicialData DeltaComparison PontryaginDef

theorem subsingleton_chains_of_isEmpty (W : Type) [TopologicalSpace W] [IsEmpty W] (p : ℕ) :
    Subsingleton (Chains ℤ W p) := by
  have : IsEmpty C(Simplex p, W) :=
    ⟨fun σ => isEmptyElim (σ (FunctionSimplex.stdSimplex.vertex 0))⟩
  exact ⟨fun a b => Finsupp.ext fun σ => isEmptyElim σ⟩

instance isEmpty_zeroSet_base {q k m r : ℕ} {Y : Type} [TopologicalSpace Y] (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    IsEmpty (zeroSet (ContinuousMap.const (Simplex m) (ThomSpace.base : ThomSpace q k Y)) F) :=
  ⟨fun x => one_ne_zero (α := ℝ) x.2⟩

namespace TransverseAdSimplex

variable (q k : ℕ) (Y : Type) [TopologicalSpace Y] (m : ℕ)

abbrev zeroPathAd : (pathMatrixAdjoint Y).ProjectiveAd (k : ℤ) ⦋m⦌ₛ :=
  AdditiveAdjoint.zeroProjectiveAdAt (pathMatrixAdjoint Y) (canonicalZeroProjectiveChain (PathLinear Y))
    (canonicalZeroProjectiveChain_isZero (PathLinear Y)) (k : ℤ) ⦋m⦌ₛ

theorem isZero_zeroAd_X {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (j : ℤ) :
    IsZero (((zeroPathAd k Y m).val.chain.obj
      (Over.mk F)).X j) :=
  Functor.map_isZero (HomologicalComplex.eval _ _ j)
    (canonicalZeroProjectiveChain_isZero (PathLinear Y))

theorem isTransverse_base :
    IsTransverseSimplex (ContinuousMap.const (Simplex m) (ThomSpace.base : ThomSpace q k Y)) where
  product := ⟨1, one_pos, fun _ _ _ _ _ _ => rfl⟩
  transverse _ _ _ h := (one_ne_zero (α := ℝ) h).elim

def zeroSimplex : TransverseAdSimplex q k Y m where
  simplex := ContinuousMap.const (Simplex m) ThomSpace.base
  isTransverse := isTransverse_base q k Y m
  ad := zeroPathAd k Y m
  cycle _ _ := 0
  cycle_eq_zero _ _ _ := rfl
  cycle_boundary _ _ := by simp
  cycle_oriented _ x := isEmptyElim x
  vertex _ _ _ := 0
  vertex_boundary _ _ σ := isEmptyElim (σ (FunctionSimplex.stdSimplex.vertex 0))
  vertex_boundary_zero _ σ := isEmptyElim (σ (FunctionSimplex.stdSimplex.vertex 0))
  vertex_natural _ _ _ σ := isEmptyElim (σ (FunctionSimplex.stdSimplex.vertex 0))
  cover_model F :=
    { surjective := fun y p c _ => by
        refine ⟨0, zero_mem _, 0, ?_⟩
        have hc : c = 0 := (isZero_zeroAd_X k Y m F p).eq_of_tgt _ _
        rw [map_zero, hc, zero_comp]
        change (0 : _) = 0 + 0
        rw [add_zero]
      injective := fun y p z _ _ _ => by
        refine ⟨0, ?_⟩
        have : IsEmpty (CoverSimplex (zeroLabel
            (ContinuousMap.const (Simplex m) (ThomSpace.base : ThomSpace q k Y)) F) y p) :=
          ⟨fun a => isEmptyElim (a.1 (FunctionSimplex.stdSimplex.vertex 0))⟩
        rw [map_zero]
        exact Finsupp.ext fun a => isEmptyElim a }
  chain_negative F j _ := isZero_zeroAd_X k Y m F j
  ad_pairing {t} F := by
    have h : ∀ (n : ℤ) (a b : AdditiveAdjoint.GradedPairing (pathMatrixAdjoint Y)
        ((zeroPathAd k Y m).val.chain.obj
          (Over.mk F)) n), a = b := fun _ a b =>
      funext fun _ => (isZero_zeroAd_X k Y m F _).eq_of_tgt _ _
    exact Prod.ext (h _ _ _) (funext fun _ => h _ _ _)

variable {q k Y m}

theorem eq_zeroSimplex (X : TransverseAdSimplex q k Y m)
    (h : X.simplex = ContinuousMap.const (Simplex m) ThomSpace.base)
    (had : X.ad = zeroPathAd k Y m) :
    X = zeroSimplex q k Y m := by
  obtain ⟨s, ht, a, c, c₀, c₁, c₂, v, v₁, v₂, v₃, v₄, v₅, v₆⟩ := X
  change s = _ at h
  change a = _ at had
  subst h had
  refine TransverseAdSimplex.ext rfl rfl (fun r F p => heq_of_eq ?_) (fun r F p => heq_of_eq ?_)
  · have := subsingleton_chains_of_isEmpty
      (zeroSet (ContinuousMap.const (Simplex m) (ThomSpace.base : ThomSpace q k Y)) F) p
    exact Subsingleton.elim _ _
  · exact funext fun σ => isEmptyElim (σ (FunctionSimplex.stdSimplex.vertex 0))

theorem restrict_zeroSimplex {r : ℕ} (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    (zeroSimplex q k Y m).restrict G = zeroSimplex q k Y r :=
  eq_zeroSimplex _ rfl (Subtype.ext (AdditiveAdjoint.zeroProjectiveAdDataAt_restrict
    (pathMatrixAdjoint Y) (canonicalZeroProjectiveChain (PathLinear Y)) (k : ℤ) G))

end TransverseAdSimplex

theorem exists_coordinate_ne {r m : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (h : r < m) :
    ∃ b : Fin (m+1), ∀ i, SemiSimplexCategory.homEquiv F i ≠ b := by
  by_contra hc
  push Not at hc
  have := Fintype.card_le_of_surjective (SemiSimplexCategory.homEquiv F) hc
  simp only [Fintype.card_fin] at this
  omega

theorem coordinatePoint_of_simplex {N : ℕ} (x : Simplex N) :
    ∃ y : closedCoordinates N, coordinatePoint y = x ∧ y.1 = simplexCoordinates x := by
  have hs : x.1 0 + ∑ i : Fin N, x.1 i.succ = 1 := by
    rw [← Fin.sum_univ_succ]
    exact x.2.2
  have hy : simplexCoordinates x ∈ closedCoordinates N := by
    refine ⟨fun i => x.2.1 _, ?_⟩
    have := x.2.1 0
    change ∑ i : Fin N, x.1 i.succ ≤ 1
    linarith
  refine ⟨⟨simplexCoordinates x, hy⟩, Subtype.ext (funext fun i => ?_), rfl⟩
  cases i using Fin.cases with
  | zero =>
    change 1 - ∑ i : Fin N, x.1 i.succ = x.1 0
    linarith
  | succ i => rfl

theorem isTransverseSimplex_of_regularSection {N n k : ℕ} {Y : Type} [TopologicalSpace Y]
    (h : C(Simplex N, ThomSpace N k Y))
    (S : RegularSection (Fin N → ℝ) (EuclideanSpace ℝ (Fin N)) n k)
    (hcl : closure S.domain ⊆ openCoordinates N)
    (hin : ∀ y : closedCoordinates N, y.1 ∈ S.domain →
      ThomSpace.projection (h (coordinatePoint y)) = S.projection y.1 ∧
        ThomSpace.vector (h (coordinatePoint y)) = S.vector y.1)
    (hout : ∀ y : closedCoordinates N, y.1 ∉ S.domain → h (coordinatePoint y) = ThomSpace.base) :
    IsTransverseSimplex h := by
  have hbase : ∀ x : Simplex N, simplexCoordinates x ∉ openCoordinates N → h x = ThomSpace.base := by
    intro x hx
    obtain ⟨y, rfl, hy⟩ := coordinatePoint_of_simplex x
    exact hout y fun hd => hx (hy ▸ hcl (subset_closure hd))
  have hface : ∀ (x : Simplex N) (i : Fin (N+1)), x.1 i = 0 → h x = ThomSpace.base := by
    intro x i hi
    refine hbase x fun hx => ?_
    cases i using Fin.cases with
    | zero =>
      have hs : x.1 0 + ∑ j : Fin N, x.1 j.succ = 1 := by
        rw [← Fin.sum_univ_succ]
        exact x.2.2
      have h₂ : ∑ j : Fin N, x.1 j.succ < 1 := hx.2
      linarith
    | succ i => exact (hx.1 i).ne' hi
  have hcompact : IsCompact (closure S.domain) := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((Metric.isBounded_closedBall (x := (0 : Fin N → ℝ)) (r := 1)).subset (hcl.trans ?_))
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hy.1 i).le]
    exact (Finset.single_le_sum (fun j _ => (hy.1 j).le) (Finset.mem_univ i)).trans hy.2.le
  have hmargin : ∀ i : Fin (N+1), ∃ ε > (0:ℝ), ∀ y ∈ closure S.domain,
      ε ≤ (Fin.cons (1 - ∑ j, y j) y : Fin (N+1) → ℝ) i := by
    intro i
    have hc : Continuous fun y : Fin N → ℝ => (Fin.cons (1 - ∑ j, y j) y : Fin (N+1) → ℝ) i := by
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        fun_prop
      | succ i =>
        simp only [Fin.cons_succ]
        fun_prop
    have hpos : ∀ y ∈ closure S.domain,
        0 < (Fin.cons (1 - ∑ j, y j) y : Fin (N+1) → ℝ) i := by
      intro y hy
      cases i using Fin.cases with
      | zero => exact sub_pos.mpr (hcl hy).2
      | succ i => exact (hcl hy).1 i
    rcases (closure S.domain).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by simp [he] at hy⟩
    · obtain ⟨y, hy, hm⟩ := hcompact.exists_isMinOn hne hc.continuousOn
      exact ⟨_, hpos y hy, fun z hz => hm hz⟩
  choose ε hε hεm using hmargin
  refine ⟨?_, ?_⟩
  · have huniv : (Finset.univ : Finset (Fin (N+1))).Nonempty := Finset.univ_nonempty
    refine ⟨Finset.univ.inf' huniv ε, (Finset.lt_inf'_iff huniv).mpr fun i _ => hε i,
      fun i x x' hx hx' _ => ?_⟩
    rw [hface x' i hx']
    obtain ⟨y, hxy, -⟩ := coordinatePoint_of_simplex x
    rw [← hxy]
    refine hout y fun hd => ?_
    have h₁ := hεm i y.1 (subset_closure hd)
    have h₂ : (Fin.cons (1 - ∑ j, y.1 j) y.1 : Fin (N+1) → ℝ) i = x.1 i :=
      congrArg (fun w : Simplex N => w.1 i) hxy
    exact absurd (hx.trans_le (Finset.inf'_le ε (Finset.mem_univ i))) (not_lt.mpr (h₂ ▸ h₁))
  · intro r F c hc h0
    have hr : r ≤ N := by
      have := Fintype.card_le_of_injective (SemiSimplexCategory.homEquiv F)
        (SemiSimplexCategory.homEquiv F).injective
      simp only [Fintype.card_fin] at this
      omega
    rcases hr.lt_or_eq with hlt | rfl
    · obtain ⟨b, hb⟩ := exists_coordinate_ne F hlt
      rw [hface _ b (simplexFace_apply_of_notMem F _ b hb)] at h0
      exact (one_ne_zero (α := ℝ) h0).elim
    · obtain rfl : F = 𝟙 _ := by
        refine SemiSimplexCategory.homEquiv.injective (RelEmbedding.ext fun i => ?_)
        rw [eq_refl_of_self (SemiSimplexCategory.homEquiv F),
          eq_refl_of_self (SemiSimplexCategory.homEquiv (𝟙 ⦋r⦌ₛ))]
      have hpt : ∀ z (hz : z ∈ openCoordinates r),
          simplexFace (𝟙 ⦋r⦌ₛ) (coordinatesSimplex z) =
            coordinatePoint ⟨z, openCoordinates_subset hz⟩ := by
        intro z hz
        rw [simplexFace_id]
        exact dite_eq_left (openCoordinates_subset hz)
      rw [hpt c hc] at h0
      have hd : c ∈ S.domain := by
        by_contra hd
        rw [hout ⟨c, openCoordinates_subset hc⟩ hd] at h0
        exact one_ne_zero (α := ℝ) h0
      have hdo : S.domain ⊆ openCoordinates r := subset_closure.trans hcl
      have hP : Set.EqOn (coordinateProjection h (𝟙 ⦋r⦌ₛ)) S.projection S.domain := by
        intro z hz
        unfold coordinateProjection
        rw [hpt z (hdo hz)]
        exact (hin ⟨z, openCoordinates_subset (hdo hz)⟩ hz).1
      have hV : Set.EqOn (coordinateVector h (𝟙 ⦋r⦌ₛ)) S.vector S.domain := by
        intro z hz
        unfold coordinateVector
        rw [hpt z (hdo hz)]
        exact (hin ⟨z, openCoordinates_subset (hdo hz)⟩ hz).2
      refine ⟨S.domain, S.isOpen_domain, hd, S.contDiffOn_projection.congr hP,
        S.contDiffOn_vector.congr hV, fun y hy => ?_⟩
      have hv : S.vector c = 0 := by
        have hlt : ThomSpace.height (h (coordinatePoint
            ⟨c, openCoordinates_subset hc⟩)) < 1 := by
          rw [h0]
          exact one_pos
        rw [← (hin ⟨c, openCoordinates_subset hc⟩ hd).2, ← norm_eq_zero,
          ThomSpace.norm_vector_of_height_lt hlt, h0]
      rw [hP hd] at hy
      obtain ⟨u, hu⟩ := S.regular c hd (by rw [hv, map_zero]) y hy
      have he : (fun z => coordinateProjection h (𝟙 ⦋r⦌ₛ) z (coordinateVector h (𝟙 ⦋r⦌ₛ) z))
          =ᶠ[𝓝 c] fun z => S.projection z (S.vector z) := by
        filter_upwards [S.isOpen_domain.mem_nhds hd] with z hz
        rw [hP hz, hV hz]
      exact ⟨u, by rw [he.fderiv_eq]; exact hu⟩

section Classes

variable (q k : ℕ) (Y : Type) [TopologicalSpace Y]

def transverseBasis (n : ℕ) (j : ℤ) (h : (n:ℤ) - k = j) (X : TransverseAdSimplex q k Y n) :
    (transverseAdChains q k Y).X j :=
  ((semiSimplicialModuleChains
      (TransverseAdSimplex.level q k Y ⋙ stableRationalFree.{1})).extendXIso
    (stableLevelEmbedding (k:ℤ)) h).inv (Finsupp.single X (1:ℚ))

variable {q k Y}

theorem d_transverseBasis_eq {s : ℕ} {j : ℤ} (h : ((s+1 : ℕ):ℤ) - k = j)
    (h' : (s:ℤ) - k = j - 1) (X X' : TransverseAdSimplex q k Y (s+1))
    (hX : ∀ G : ⦋s⦌ₛ ⟶ ⦋s+1⦌ₛ, X.restrict G = X'.restrict G) :
    (transverseAdChains q k Y).d j (j-1) (transverseBasis q k Y (s+1) j h X) =
      (transverseAdChains q k Y).d j (j-1) (transverseBasis q k Y (s+1) j h X') := by
  let K := semiSimplicialModuleChains
    (TransverseAdSimplex.level q k Y ⋙ stableRationalFree.{1})
  have hd : (transverseAdChains q k Y).d j (j-1) =
      (K.extendXIso (stableLevelEmbedding (k:ℤ)) h).hom ≫ K.d (s+1) s ≫
        (K.extendXIso (stableLevelEmbedding (k:ℤ)) h').inv :=
    extend_d_eq _ _ h h'
  have he : ∀ a : TransverseAdSimplex q k Y (s+1),
      (transverseAdChains q k Y).d j (j-1) (transverseBasis q k Y (s+1) j h a) =
        (K.extendXIso (stableLevelEmbedding (k:ℤ)) h').inv
          (chainBd (TransverseAdSimplex.level q k Y) s (Finsupp.single a 1)) := by
    intro a
    rw [hd]
    exact congrArg (fun v => (K.extendXIso (stableLevelEmbedding (k:ℤ)) h').inv (K.d (s+1) s v))
      (Iso.inv_hom_id_apply (K.extendXIso (stableLevelEmbedding (k:ℤ)) h) (Finsupp.single a 1))
  rw [he, he]
  refine congrArg _ ((chainBd_single_rat (A := TransverseAdSimplex.level q k Y) s X).trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (chainBd_single_rat (A := TransverseAdSimplex.level q k Y) s X').symm))
  exact congrArg (fun b => (-1:ℚ)^i.val • Finsupp.single b (1:ℚ)) (hX _)

theorem shiftedSetChainMap_transverseBasis (n : ℕ) (j : ℤ) (h : (n:ℤ) - k = j)
    (X : TransverseAdSimplex q k Y n) :
    singularShiftedEquiv (k:ℤ) (ThomSpace q k Y) n j h
        ((shiftedSetChainMap (transverseAdSimplexMap q k Y) (k:ℤ)).f j
          (transverseBasis q k Y n j h X)) =
      Chains.generator X.simplex := by
  unfold transverseBasis
  rw [shiftedSetChainMap_single (k:ℤ) (transverseAdSimplexMap q k Y) n j h X]
  change singularChainsEquiv (ThomSpace q k Y) n
    ((shiftedIso (k:ℤ) (ThomSpace q k Y) n j h).hom
      ((shiftedIso (k:ℤ) (ThomSpace q k Y) n j h).inv (singularBasis n X.simplex))) = _
  rw [Iso.inv_hom_id_apply]
  exact singularChainsEquiv_basis n X.simplex

end Classes

theorem homologyMap_thomChain_collapse {q r m : ℕ} (F : FiberClass r) {Y : Type}
    [TopologicalSpace Y]
    (X : TransverseAdSimplex q (r+2) Y (r+2+m+1))
    (hX : ∀ G : ⦋r+2+m⦌ₛ ⟶ ⦋r+2+m+1⦌ₛ,
      X.restrict G = TransverseAdSimplex.zeroSimplex q (r+2) Y (r+2+m))
    (z : Chains ℚ (OrientedPlane q (r+2) × Y) (m+1))
    (hz : Chains.boundary ℚ m z = 0)
    (hu : Chains.generator X.simplex - Chains.generator
          (ContinuousMap.const (Simplex (r+2+m+1)) (ThomSpace.base :
            ThomSpace q (r+2) Y)) ∈
        (singularComplex ℚ (ThomSpace q (r+2) Y)).cycles (r+2+m+1))
    (e : (singularComplex ℚ (ThomSpace q (r+2) Y)).cycleClass _ hu =
      F.thomEquiv q Y (m+1) ((singularComplex ℚ _).cycleClass z hz)) :
    ∃ (x : (transverseAdChains q (r+2) Y).cycles ((m+1 : ℕ):ℤ))
      (w : (shiftedSingular 0 (OrientedPlane q (r+2) × Y)).cycles ((m+1 : ℕ):ℤ))
      (hx : ((r+2+m+1 : ℕ):ℤ) - ((r+2 : ℕ):ℤ) = ((m+1 : ℕ):ℤ))
      (hw : ((m+1 : ℕ):ℤ) - 0 = ((m+1 : ℕ):ℤ)),
      (transverseAdChains q (r+2) Y).iCycles _ x =
          transverseBasis q (r+2) Y (r+2+m+1) _ hx X -
            transverseBasis q (r+2) Y (r+2+m+1) _ hx
              (TransverseAdSimplex.zeroSimplex q (r+2) Y (r+2+m+1)) ∧
        singularShiftedEquiv 0 (OrientedPlane q (r+2) × Y) (m+1) _ hw
            ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).iCycles _ w) = z ∧
        homologyMap (ThomSpace.thomChain F) ((m+1 : ℕ):ℤ)
            ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).homologyπ _ w) =
          homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) Y)
              ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) ((m+1 : ℕ):ℤ)
            ((transverseAdChains q (r+2) Y).homologyπ _ x) := by
  have hx : ((r+2+m+1 : ℕ):ℤ) - ((r+2 : ℕ):ℤ) = ((m+1 : ℕ):ℤ) := by push_cast; ring
  have hx' : ((r+2+m : ℕ):ℤ) - ((r+2 : ℕ):ℤ) = ((m+1 : ℕ):ℤ) - 1 := by push_cast; ring
  have hw : ((m+1 : ℕ):ℤ) - 0 = ((m+1 : ℕ):ℤ) := sub_zero _
  have hw' : (m:ℤ) - 0 = ((m+1 : ℕ):ℤ) - 1 := by push_cast; ring
  let Z := TransverseAdSimplex.zeroSimplex q (r+2) Y (r+2+m+1)
  let a := transverseBasis q (r+2) Y (r+2+m+1) _ hx X -
    transverseBasis q (r+2) Y (r+2+m+1) _ hx Z
  have ha : (transverseAdChains q (r+2) Y).d ((m+1 : ℕ):ℤ) (((m+1 : ℕ):ℤ)-1) a = 0 := by
    rw [map_sub, sub_eq_zero]
    exact d_transverseBasis_eq (s := r+2+m) hx hx' X Z fun G =>
      (hX G).trans (TransverseAdSimplex.restrict_zeroSimplex G).symm
  let b := (singularShiftedEquiv 0 (OrientedPlane q (r+2) × Y) (m+1) _ hw).symm z
  have hbz : singularShiftedEquiv 0 (OrientedPlane q (r+2) × Y) (m+1) _ hw b = z :=
    LinearEquiv.apply_symm_apply _ _
  have hb : (shiftedSingular 0 (OrientedPlane q (r+2) × Y)).d ((m+1 : ℕ):ℤ)
      (((m+1 : ℕ):ℤ)-1) b = 0 := by
    refine (singularShiftedEquiv 0 (OrientedPlane q (r+2) × Y) m _ hw').injective ?_
    rw [map_zero]
    exact (singularShiftedEquiv_d 0 _ m _ _ hw hw' b).trans (hbz.symm ▸ hz)
  obtain ⟨x, hxa⟩ := exists_cycles_of_d_eq_zero _ a ha
  obtain ⟨w, hwb⟩ := exists_cycles_of_d_eq_zero _ b hb
  refine ⟨x, w, hx, hw, hxa, by rw [hwb]; exact hbz, ?_⟩
  let g := shiftedSetChainMap (transverseAdSimplexMap q (r+2) Y) ((r+2 : ℕ):ℤ) ≫
    ThomSpace.thomProjection
  let P := oaiShifted ((r+2 : ℕ):ℤ) (ThomSpace.relativeComplex q r Y)
  obtain ⟨v, hv⟩ := (F.thomEquiv_eq_iff (m+1) z hz _ hu).mp e.symm
  have ht : (((r+2+(m+1) : ℕ)) : ℤ) - ((r+2 : ℕ):ℤ) = ((m+1 : ℕ):ℤ) := hx
  have ht' : (((r+2+(m+1)+1 : ℕ)) : ℤ) - ((r+2 : ℕ):ℤ) = ((m+1 : ℕ):ℤ)+1 := by
    push_cast; ring
  let R := ThomSpace.relativeProjection q r Y
  have hR := (ThomSpace.relativeProjection_mem_iff (q := q) (r := r) (Y := Y) _ _).mpr hv
  have hR' : R.f (r+2+(m+1)) (Chains.generator X.simplex - Chains.generator
        (ContinuousMap.const (Simplex (r+2+m+1)) (ThomSpace.base : ThomSpace q (r+2) Y))) =
      R.f (r+2+(m+1)) (Chains.push ℚ (ThomSpace.universalDisk q (r+2) Y) (r+2+(m+1))
          (F.thom ContinuousMap.fst (m+1) z)) +
        R.f (r+2+(m+1)) (Chains.boundary ℚ (r+2+(m+1)) v) := by
    refine sub_eq_zero.mp (Eq.trans (Eq.symm ?_) hR)
    refine (map_sub (R.f (r+2+(m+1))) _ _).trans ?_
    exact (congrArg (· - R.f (r+2+(m+1)) (Chains.boundary ℚ (r+2+(m+1)) v))
      (map_sub (R.f (r+2+(m+1))) _ _)).trans (sub_sub _ _ _)
  have hga : oaiEquiv ((r+2 : ℕ):ℤ) (ThomSpace.relativeComplex q r Y) (r+2+(m+1)) _ ht
      (g.f _ a) = R.f (r+2+(m+1)) (Chains.generator X.simplex - Chains.generator
        (ContinuousMap.const (Simplex (r+2+m+1)) (ThomSpace.base :
          ThomSpace q (r+2) Y))) := by
    refine (ThomSpace.thomProjection_apply (r+2+(m+1)) _ ht _).trans (congrArg (R.f _) ?_)
    change singularShiftedEquiv ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y) (r+2+m+1) _ hx
      ((shiftedSetChainMap (transverseAdSimplexMap q (r+2) Y) ((r+2 : ℕ):ℤ)).f _ a) = _
    rw [map_sub, map_sub]
    exact congrArg₂ (· - ·) (shiftedSetChainMap_transverseBasis _ _ hx X)
      (shiftedSetChainMap_transverseBasis _ _ hx Z)
  have hfb : oaiEquiv ((r+2 : ℕ):ℤ) (ThomSpace.relativeComplex q r Y) (r+2+(m+1)) _ ht
      ((ThomSpace.thomChain F).f _ b) = ThomSpace.thomChainLevel F (m+1) z :=
    (ThomSpace.thomChain_apply F (m+1) _ hw ht b).trans
      (congrArg (ThomSpace.thomChainLevel F (m+1)) hbz)
  have hbd : P.d (((m+1 : ℕ):ℤ)+1) ((m+1 : ℕ):ℤ)
      (-(oaiEquiv ((r+2 : ℕ):ℤ) (ThomSpace.relativeComplex q r Y) (r+2+(m+1)+1) _ ht').symm
        (R.f (r+2+(m+1)+1) v)) =
      (ThomSpace.thomChain F).f _ b - g.f _ a := by
    refine (oaiEquiv ((r+2 : ℕ):ℤ) (ThomSpace.relativeComplex q r Y)
      (r+2+(m+1)) _ ht).injective ?_
    rw [map_sub, hfb, hga, map_neg, map_neg]
    refine (congrArg Neg.neg ((oaiEquiv_d _ _ (r+2+(m+1)) _ _ ht' ht _).trans
      (congrArg _ (LinearEquiv.apply_symm_apply _ _)))).trans ?_
    rw [show (ThomSpace.relativeComplex q r Y).d (r+2+(m+1)) (R.f (r+2+(m+1)+1) v) =
        R.f (r+2+(m+1)) (Chains.boundary ℚ (r+2+(m+1)) v) from (R.comm (r+2+(m+1)) v).symm, hR']
    change -_ = R.f _ (F.thom _ (m+1) z |> Chains.push ℚ _ _) - _
    abel
  have key : homologyMap (ThomSpace.thomChain F) ((m+1 : ℕ):ℤ)
        ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).homologyπ _ w) -
      homologyMap g ((m+1 : ℕ):ℤ)
        ((transverseAdChains q (r+2) Y).homologyπ _ x) = 0 := by
    have h₁ := ConcreteCategory.congr_hom
      (homologyπ_naturality (ThomSpace.thomChain F) ((m+1 : ℕ):ℤ)) w
    have h₂ := ConcreteCategory.congr_hom (homologyπ_naturality g ((m+1 : ℕ):ℤ)) x
    have h₃ := ConcreteCategory.congr_hom (cyclesMap_i (ThomSpace.thomChain F) ((m+1 : ℕ):ℤ)) w
    have h₄ := ConcreteCategory.congr_hom (cyclesMap_i g ((m+1 : ℕ):ℤ)) x
    simp only [ConcreteCategory.comp_apply] at h₁ h₂ h₃ h₄
    rw [h₁, h₂, ← map_sub, homologyClass_eq_zero_iff]
    refine ⟨_, hbd.trans ?_⟩
    refine Eq.trans ?_ ((map_sub (P.iCycles ((m+1 : ℕ):ℤ)).hom _ _).trans
      (congrArg₂ (· - ·) h₃ h₄)).symm
    rw [hwb, hxa]
  exact sub_eq_zero.mp key

theorem exists_transverseSimplex_of_zeroFaces {q s k : ℕ} {Y : Type} [TopologicalSpace Y]
    (h : C(Simplex (s+1), ThomSpace q k Y)) (ht : IsTransverseSimplex h)
    (hb : ∀ u ∈ SimplexBoundary.boundary (s+1), h u = ThomSpace.base)
    (hModel : ProjectiveModels q k (s+1) Y)
    (hNondeg : BoundaryNondegeneracy q k (s+1) Y) :
    ∃ X : TransverseAdSimplex q k Y (s+1), X.simplex = h ∧
      ∀ G : ⦋s⦌ₛ ⟶ ⦋s+1⦌ₛ,
        X.restrict G = TransverseAdSimplex.zeroSimplex q k Y s := by
  let W : FaceSystem q k (s+1) Y :=
    { simplex := h
      transverse := ht
      face := fun F _ => TransverseAdSimplex.zeroSimplex q k Y F.left.len
      face_simplex := fun F hF => by
        refine ContinuousMap.ext fun x => ?_
        obtain ⟨b, hb'⟩ := exists_coordinate_ne F.hom hF
        exact (hb _ ⟨b, simplexFace_apply_of_notMem F.hom x b hb'⟩).symm
      compat := fun f _ _ => (TransverseAdSimplex.restrict_zeroSimplex _).symm }
  obtain ⟨E⟩ := W.nonempty_extension hModel
  exact ⟨E.toSimplex hNondeg, rfl, fun G =>
    E.restrict_toSimplex hNondeg (Over.mk G) (Nat.lt_succ_self s)⟩

theorem exists_zeroSet_homeomorph {N n k : ℕ} {Y : Type} [TopologicalSpace Y] {M : Type}
    [TopologicalSpace M] [CompactSpace M]
    (h : C(Simplex N, ThomSpace N k Y))
    (S : RegularSection (Fin N → ℝ) (EuclideanSpace ℝ (Fin N)) n k)
    (hdom : S.domain ⊆ openCoordinates N)
    (hin : ∀ y : closedCoordinates N, y.1 ∈ S.domain →
      ThomSpace.height (h (coordinatePoint y)) < 1 ∧
        ThomSpace.projection (h (coordinatePoint y)) = S.projection y.1 ∧
        ThomSpace.vector (h (coordinatePoint y)) = S.vector y.1)
    (hout : ∀ y : closedCoordinates N, y.1 ∉ S.domain → h (coordinatePoint y) = ThomSpace.base)
    (φ : M ≃ₜ S.ZeroSet) :
    ∃ (ψ : M ≃ₜ zeroSet h (𝟙 ⦋N⦌ₛ)) (hc : ∀ x, (φ x).1 ∈ closedCoordinates N),
      ∀ x, (ψ x).1 = coordinatePoint ⟨(φ x).1, hc x⟩ := by
  have hc : ∀ x, (φ x).1 ∈ closedCoordinates N := fun x =>
    openCoordinates_subset (hdom (φ x).2.1)
  have hz : ∀ x, coordinatePoint ⟨(φ x).1, hc x⟩ ∈ zeroSet h (𝟙 ⦋N⦌ₛ) := by
    intro x
    change ThomSpace.height (h (simplexFace (𝟙 ⦋N⦌ₛ) (coordinatePoint ⟨(φ x).1, hc x⟩))) = 0
    rw [simplexFace_id]
    obtain ⟨hlt, hp, hv⟩ := hin ⟨(φ x).1, hc x⟩ (φ x).2.1
    have hfix := (ThomSpace.data_of_height_lt hlt).2.2.2.1
    rw [hp, hv] at hfix
    have h0 : S.vector (φ x).1 = 0 := hfix.symm.trans (φ x).2.2
    rw [← ThomSpace.norm_vector_of_height_lt hlt, hv, h0, norm_zero]
  let ψ₀ : M → zeroSet h (𝟙 ⦋N⦌ₛ) := fun x => ⟨_, hz x⟩
  have hcont : Continuous ψ₀ := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    have hφ : Continuous fun x => (φ x).1 := continuous_subtype_val.comp φ.continuous
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact continuous_const.sub (continuous_finsetSum _ fun j _ => (continuous_apply j).comp hφ)
    | succ i =>
      simp only [Fin.cons_succ]
      exact (continuous_apply i).comp hφ
  have hbij : Function.Bijective ψ₀ := by
    refine ⟨fun a b hab => φ.injective (Subtype.ext ?_), fun z => ?_⟩
    · have h₁ := congrArg (fun w : zeroSet h (𝟙 ⦋N⦌ₛ) => simplexCoordinates w.1) hab
      exact h₁
    · obtain ⟨y, hy, -⟩ := coordinatePoint_of_simplex z.1
      have h0 : ThomSpace.height (h (coordinatePoint y)) = 0 := by
        have h₁ : ThomSpace.height (h (simplexFace (𝟙 ⦋N⦌ₛ) z.1)) = 0 := z.2
        rwa [simplexFace_id, ← hy] at h₁
      have hd : y.1 ∈ S.domain := by
        by_contra hd
        rw [hout y hd] at h0
        exact one_ne_zero (α := ℝ) h0
      obtain ⟨hlt, -, hv⟩ := hin y hd
      have hv0 : S.vector y.1 = 0 := by
        rw [← hv, ← norm_eq_zero, ThomSpace.norm_vector_of_height_lt hlt, h0]
      have hmem : S.value y.1 = 0 := by
        change S.projection y.1 (S.vector y.1) = 0
        rw [hv0, map_zero]
      refine ⟨φ.symm ⟨y.1, hd, hmem⟩, Subtype.ext ?_⟩
      refine Eq.trans ?_ hy
      have e := congrArg Subtype.val (φ.apply_symm_apply ⟨y.1, hd, hmem⟩)
      exact congrArg coordinatePoint (Subtype.ext e)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ₀ hbij) hcont, hc,
    fun _ => rfl⟩

theorem exists_collapseTransverseClass {r m : ℕ} (F : FiberClass r) :
    ∃ t : ℚ, t ≠ 0 ∧
      ∀ (M : ClosedOrientedManifold.{0} (m+1))
        [IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space] [Nonempty M.space]
        (Y : Type) [TopologicalSpace Y] [Nonempty Y]
        (T : TubularEmbedding M.space (m+1) (r+2+m+1)) (f : C(M.space, Y))
        (_ : ProjectiveModels (r+2+m+2) (r+2) (r+2+m+1) Y)
        (_ : BoundaryNondegeneracy (r+2+m+2) (r+2) (r+2+m+1) Y),
        ∃ (γ : C(M.space, OrientedPlane (r+2+m+1) (r+2)))
          (X : TransverseAdSimplex (r+2+m+2) (r+2) Y (r+2+m+1))
          (ψ : M.space ≃ₜ zeroSet X.simplex (𝟙 ⦋r+2+m+1⦌ₛ))
          (x : (transverseAdChains (r+2+m+2) (r+2) Y).cycles ((m+1 : ℕ):ℤ))
          (w : (shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × Y)).cycles ((m+1 : ℕ):ℤ))
          (z : Chains ℚ (OrientedPlane (r+2+m+2) (r+2) × Y) (m+1))
          (hz : z ∈ (singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × Y)).cycles (m+1))
          (hx : ((r+2+m+1 : ℕ):ℤ) - ((r+2 : ℕ):ℤ) = ((m+1 : ℕ):ℤ))
          (hw : ((m+1 : ℕ):ℤ) - 0 = ((m+1 : ℕ):ℤ)),
          (∀ y, (γ y).projection = T.normalProjection (T.embed y)) ∧
          (∃ (cc : M.space → OpenPartialHomeomorph M.space (Fin (m+1) → ℝ)) (s : M.space → ℤ),
            (∀ y, y ∈ (cc y).source) ∧
            (∀ y, cc y ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space) ∧
            (∀ y, IsUnit (s y)) ∧
            (∀ y w (hw : w ∈ (cc y).source), chartSign M (cc y) w hw = s y) ∧
            ∀ y w, w ∈ (cc y).source → ∀ A : Frame (r+2+m+1) (r+2),
              γ w = Quotient.mk (frameSetoid _ _) A ↔
                frameProjection A.1 = T.normalProjection (T.embed w) ∧
                  0 < (s y : ℝ) * (normalMatrix
                    (show r+2+m+1 = (m+1)+(r+2) by omega) (T.chartDerivative (cc y) w) A.1).det) ∧
          (∀ y, X.simplex (ψ y).1 = ThomSpace.point (planeInclusion (γ y)) 0 (f y)) ∧
          (∀ y, zeroLabel X.simplex (𝟙 ⦋r+2+m+1⦌ₛ) (ψ y) = f y) ∧
          (∀ y, simplexCoordinates (ψ y).1 = T.embed y) ∧
          (∀ G : ⦋r+2+m⦌ₛ ⟶ ⦋r+2+m+1⦌ₛ,
            X.restrict G = TransverseAdSimplex.zeroSimplex (r+2+m+2) (r+2) Y (r+2+m)) ∧
          (transverseAdChains (r+2+m+2) (r+2) Y).iCycles _ x =
            transverseBasis (r+2+m+2) (r+2) Y (r+2+m+1) _ hx X -
              transverseBasis (r+2+m+2) (r+2) Y (r+2+m+1) _ hx
                (TransverseAdSimplex.zeroSimplex (r+2+m+2) (r+2) Y (r+2+m+1)) ∧
          (singularComplex ℚ _).cycleClass z hz =
            t • rationalOAIEquiv (TopCat.of (OrientedPlane (r+2+m+2) (r+2) × Y)) (m+1)
              (rationalHomologyMap (TopCat.ofHom ((planeInclusion.comp γ).prodMk f) :
                M.space ⟶ TopCat.of (OrientedPlane (r+2+m+2) (r+2) × Y)) (m+1)
                M.rationalFundamentalClass) ∧
          singularShiftedEquiv 0 (OrientedPlane (r+2+m+2) (r+2) × Y) (m+1) _ hw
              ((shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × Y)).iCycles _ w) = z ∧
          homologyMap (ThomSpace.thomChain F) ((m+1 : ℕ):ℤ)
              ((shiftedSingular 0 (OrientedPlane (r+2+m+2) (r+2) × Y)).homologyπ _ w) =
            homologyMap (shiftedSetChainMap (transverseAdSimplexMap (r+2+m+2) (r+2) Y)
                ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) ((m+1 : ℕ):ℤ)
              ((transverseAdChains (r+2+m+2) (r+2) Y).homologyπ _ x) ∧
          ∃ (ε : ℝ) (O : Set (Fin (r+2+m+1) → ℝ)), 0 < ε ∧ IsOpen O ∧
            O ⊆ openCoordinates (r+2+m+1) ∩ T.neighbourhood ∧ (∀ y, T.embed y ∈ O) ∧
            ∀ y : closedCoordinates (r+2+m+1), y.1 ∈ O →
              X.simplex (coordinatePoint y) = ThomSpace.stabilize (r+2+m+1) (r+2) Y
                (ThomSpace.point (γ (T.proj y.1)) (ε⁻¹ • T.section' y.1) (f (T.proj y.1))) := by
  obtain ⟨t, ht, hcol⟩ := exists_collapse_scalar F m
  refine ⟨t, ht, ?_⟩
  intro M hM _ Y _ _ T f hModel hNondeg
  have := M.hausdorff
  have := M.compact
  have hN : r+2+m+1 = (m+1)+(r+2) := by omega
  obtain ⟨c, s, hcs, hc, hs, hsign, hcoh⟩ := exists_orientationSigns M hM
  obtain ⟨γ, hγ, hγc⟩ := T.exists_normalOrientation hN (by omega) c s hcs hc hs hcoh
  obtain ⟨h, S, ε, φ, hε, hbd, hdom, hcl, hSP, hSv, hφ, hin, hout, hlab, hpt⟩ :=
    T.exists_collapse hN γ hγ f
  have hin' : ∀ y : closedCoordinates (r+2+m+1), y.1 ∈ S.domain →
      ThomSpace.height (h (coordinatePoint y)) < 1 ∧
        ThomSpace.projection (h (coordinatePoint y)) = S.projection y.1 ∧
        ThomSpace.vector (h (coordinatePoint y)) = S.vector y.1 := fun y hy => by
    obtain ⟨h₁, h₂, h₃⟩ := hin y hy
    exact ⟨h₁, h₂.trans (hSP _).symm, h₃.trans (hSv _).symm⟩
  have htr : IsTransverseSimplex h :=
    isTransverseSimplex_of_regularSection h S hcl (fun y hy => (hin' y hy).2) hout
  let i := ThomSpace.stabilize (r+2+m+1) (r+2) Y
  obtain ⟨X, hXh, hXf⟩ := exists_transverseSimplex_of_zeroFaces (s := r+2+m) (i.comp h)
    (isTransverseSimplex_stabilize h htr)
    (fun u hu => (congrArg i (hbd u hu)).trans ThomSpace.stabilize_base) hModel hNondeg
  have hzero : ∀ y ∈ S.domain, T.section' y = 0 → y ∈ range T.embed := by
    intro y hy h0
    have hv : S.value y = 0 := by
      change S.projection y (S.vector y) = 0
      rw [hSv, h0, smul_zero, map_zero]
    exact ⟨φ.symm ⟨y, hy, hv⟩,
      (hφ _).symm.trans (congrArg Subtype.val (φ.apply_symm_apply _))⟩
  obtain ⟨hu, e⟩ := hcol M Y T hN ε hε γ hγ c s hcs hc hs hsign
    (fun y w hw A hA => ((hγc y w hw A).mp hA).2) f h hbd S.domain S.isOpen_domain hdom
    (fun y => hφ y ▸ (φ y).2.1) hzero
    (fun y hy => ⟨(hin y hy).1, (hin y hy).2.2⟩) hpt hout
  let mP : C(OrientedPlane (r+2+m+1) (r+2) × Y, OrientedPlane (r+2+m+2) (r+2) × Y) :=
    planeInclusion.prodMap (ContinuousMap.id Y)
  let g : M.space ⟶ TopCat.of (OrientedPlane (r+2+m+1) (r+2) × Y) := TopCat.ofHom (γ.prodMk f)
  obtain ⟨z, hz, ez⟩ := (singularComplex ℚ (OrientedPlane (r+2+m+2) (r+2) × Y)).exists_representative
    (m+1) (t • rationalOAIEquiv (TopCat.of (OrientedPlane (r+2+m+2) (r+2) × Y)) (m+1)
      (rationalHomologyMap (TopCat.ofHom ((planeInclusion.comp γ).prodMk f) :
        M.space ⟶ TopCat.of (OrientedPlane (r+2+m+2) (r+2) × Y)) (m+1)
        M.rationalFundamentalClass))
  have hpush : (inducedMap ℚ i).f (r+2+m+1) (Chains.generator h - Chains.generator
        (ContinuousMap.const (Simplex (r+2+m+1)) (ThomSpace.base :
          ThomSpace (r+2+m+1) (r+2) Y))) =
      Chains.generator X.simplex - Chains.generator
        (ContinuousMap.const (Simplex (r+2+m+1)) (ThomSpace.base :
          ThomSpace (r+2+m+2) (r+2) Y)) := by
    rw [hXh]
    exact (map_sub ((inducedMap ℚ i).f (r+2+m+1)) _ _).trans
      (congrArg₂ (· - ·) (push_generator ℚ i h) (push_generator ℚ i _))
  have hu' : Chains.generator X.simplex - Chains.generator
        (ContinuousMap.const (Simplex (r+2+m+1)) (ThomSpace.base :
          ThomSpace (r+2+m+2) (r+2) Y)) ∈
      (singularComplex ℚ (ThomSpace (r+2+m+2) (r+2) Y)).cycles (r+2+m+1) :=
    hpush ▸ (inducedMap ℚ i).maps_cycles hu
  have e' : (singularComplex ℚ (ThomSpace (r+2+m+2) (r+2) Y)).cycleClass _ hu' =
      F.thomEquiv (r+2+m+2) Y (m+1) ((singularComplex ℚ _).cycleClass z hz) := by
    have h₁ : Homology.map ℚ i (r+2+(m+1)) ((singularComplex ℚ _).cycleClass _ hu) =
        (singularComplex ℚ (ThomSpace (r+2+m+2) (r+2) Y)).cycleClass _ hu' :=
      ((inducedMap ℚ i).homologyMap_cycleClass hu).trans (by congr 1)
    refine h₁.symm.trans ((congrArg (Homology.map ℚ i (r+2+(m+1))) e).trans ?_)
    refine (map_smul _ t _).trans ?_
    rw [ez]
    refine Eq.trans ?_ (map_smul _ t _).symm
    refine congrArg (t • ·) ((F.thomEquiv_stabilize Y (m+1) _).symm.trans
      (congrArg (F.thomEquiv (r+2+m+2) Y (m+1)) ?_))
    refine (rationalOAIEquiv_natural (TopCat.ofHom mP : TopCat.of
      (OrientedPlane (r+2+m+1) (r+2) × Y) ⟶ TopCat.of (OrientedPlane (r+2+m+2) (r+2) × Y))
      (m+1) _).symm.trans ?_
    refine congrArg (rationalOAIEquiv (TopCat.of (OrientedPlane (r+2+m+2) (r+2) × Y)) (m+1)) ?_
    exact (LinearMap.congr_fun (rationalHomologyMap_comp g (TopCat.ofHom mP : TopCat.of
      (OrientedPlane (r+2+m+1) (r+2) × Y) ⟶ TopCat.of (OrientedPlane (r+2+m+2) (r+2) × Y))
      (m+1)) M.rationalFundamentalClass).symm
  obtain ⟨x, w, hx, hw, hxa, hwz, heq⟩ := homologyMap_thomChain_collapse F X hXf z hz hu' e'
  obtain ⟨ψ₀, hψc, hψ⟩ := exists_zeroSet_homeomorph h S (fun y hy => (hdom hy).1) hin' hout
    φ.toHomeomorph
  have hzs : zeroSet h (𝟙 ⦋r+2+m+1⦌ₛ) = zeroSet X.simplex (𝟙 ⦋r+2+m+1⦌ₛ) := by
    rw [hXh]
    ext u
    change _ ↔ ThomSpace.height (i (h (simplexFace (𝟙 ⦋r+2+m+1⦌ₛ) u))) = 0
    rw [ThomSpace.height_stabilize]
    rfl
  let ψ := ψ₀.trans (Homeomorph.setCongr hzs)
  have hval : ∀ y, X.simplex (ψ y).1 = ThomSpace.point (planeInclusion (γ y)) 0 (f y) := by
    intro y
    change X.simplex (ψ₀ y).1 = _
    rw [hXh, hψ y]
    change i (h (coordinatePoint _)) = _
    have hy : T.embed y ∈ S.domain := hφ y ▸ (φ y).2.1
    have h0 : T.section' (T.embed y) = 0 := by
      unfold TubularEmbedding.section'
      rw [T.retraction_embed, sub_self, map_zero, map_zero]
    have hp : T.proj (T.embed y) = y :=
      T.isEmbedding.injective ((T.embed_proj _ (T.embed_mem_neighbourhood y)).trans
        (T.retraction_embed y))
    have h₁ := hpt ⟨(φ y).1, hψc y⟩ (φ y).2.1
    have e : (⟨(φ y).1, hψc y⟩ : closedCoordinates (r+2+m+1)) =
        ⟨T.embed y, hφ y ▸ hψc y⟩ := Subtype.ext (hφ y)
    refine (congrArg (fun a => i (h (coordinatePoint a))) e).trans ?_
    have h₂ := hpt ⟨T.embed y, hφ y ▸ hψc y⟩ hy
    rw [h₂, hp, h0, smul_zero]
    refine (ThomSpace.stabilize_point _ _ _).trans ?_
    rw [map_zero]
  refine ⟨γ, X, ψ, x, w, z, hz, hx, hw, hγ, ⟨c, s, hcs, hc, hs, hsign, hγc⟩, hval,
    fun y => ?_, fun y => ?_, hXf, hxa, ez, hwz, heq,
    ε, S.domain, hε, S.isOpen_domain, hdom, fun y => hφ y ▸ (φ y).2.1, fun y hy => ?_⟩
  · have h₁ := hlab y ⟨(φ y).1, hψc y⟩ (hφ y)
    refine Eq.trans ?_ h₁
    change ThomSpace.label (X.simplex (simplexFace (𝟙 ⦋r+2+m+1⦌ₛ) (ψ₀ y).1)) = _
    rw [simplexFace_id, hψ y, hXh]
    exact ThomSpace.label_stabilize _
  · change simplexCoordinates (ψ₀ y).1 = _
    rw [hψ y]
    exact hφ y
  · rw [hXh]
    exact congrArg i (hpt y hy)

end Novikov
