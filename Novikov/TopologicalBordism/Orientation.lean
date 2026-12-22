module

public import Novikov.TopologicalBordism.LocalDegree
public import Novikov.CollaredFundamentalClass
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings

@[expose] public section

noncomputable section

open Set Topology Filter CategoryTheory
open OAI.Topology.SingularHomology OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov

theorem chartLocalClass_congr_centeredChart {M : Type} [TopologicalSpace M] [T1Space M] (m : ℕ)
    (e e' : OpenPartialHomeomorph M (Fin m → ℝ)) (x : M) (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (h : centeredChart m e x = centeredChart m e' x) :
    chartLocalClass m e x hx = chartLocalClass m e' x hx' := by
  have key : chartIso m e x hx m = chartIso m e' x hx' m :=
    Iso.ext (congrArg Iso.hom (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_congr
      (X := TopCat.of M) (Y := TopCat.of (Fin m → ℝ)) h x 0 hx hx' (centeredChart_at_point m e x)
      (centeredChart_at_point m e' x) m))
  unfold chartLocalClass
  rw [key]

def orientedChainCoordinateOfEuclidean (m : ℕ) (v : Fin m → ℝ) :
    Relative.Homology ℤ ({v}ᶜ : Set (Fin m → ℝ)) m ≃ₗ[ℤ] ℤ :=
  (relativeEquivChains (TopCat.of (Fin m → ℝ)) ({v}ᶜ : Set (Fin m → ℝ)) m).symm.trans
    (chartIso m (OpenPartialHomeomorph.refl (Fin m → ℝ)) v (mem_univ v) m ≪≫
      RealLocalHomology.Cycles.topIso m).toLinearEquiv

theorem orientedChainCoordinateOfEuclidean_class (m : ℕ) (v : Fin m → ℝ) :
    orientedChainCoordinateOfEuclidean m v
      (relativeEquivChains (TopCat.of (Fin m → ℝ)) ({v}ᶜ : Set (Fin m → ℝ)) m
        (chartLocalClass m (OpenPartialHomeomorph.refl (Fin m → ℝ)) v (mem_univ v))) = 1 := by
  have key {M₁ M₂ M₃ : ModuleCat.{0} ℤ} (f : M₁ ≅ M₂) (g : M₂ ≅ M₃) (y : M₃) :
      (f ≪≫ g).toLinearEquiv (f.inv (g.inv y)) = y :=
    ConcreteCategory.congr_hom (f ≪≫ g).inv_hom_id y
  refine (congrArg (chartIso m (OpenPartialHomeomorph.refl (Fin m → ℝ)) v (mem_univ v) m ≪≫
      RealLocalHomology.Cycles.topIso m).toLinearEquiv
    ((relativeEquivChains (TopCat.of (Fin m → ℝ)) ({v}ᶜ : Set (Fin m → ℝ)) m).symm_apply_apply
      _)).trans ?_
  exact key (chartIso m (OpenPartialHomeomorph.refl (Fin m → ℝ)) v (mem_univ v) m)
    (RealLocalHomology.Cycles.topIso m) (1 : ℤ)

def translationMap (m : ℕ) (v : Fin m → ℝ) : C(Fin m → ℝ, Fin m → ℝ) :=
  ⟨fun w => v + w, continuous_const.add continuous_id⟩

theorem mapsTo_translationMap (m : ℕ) (v : Fin m → ℝ) :
    MapsTo (translationMap m v) ({0}ᶜ : Set (Fin m → ℝ)) ({v}ᶜ : Set (Fin m → ℝ)) :=
  fun _ hw e => hw (add_eq_left.mp e)

theorem translationClass_eq_chartLocalClass (m : ℕ) (v : Fin m → ℝ) :
    (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin m → ℝ)) ({v}ᶜ : Set (Fin m → ℝ)) (translationMap m v)
      (mapsTo_translationMap m v)).homologyMap m (localStandardClass m) =
    relativeEquivChains (TopCat.of (Fin m → ℝ)) ({v}ᶜ : Set (Fin m → ℝ)) m
      (chartLocalClass m (OpenPartialHomeomorph.refl (Fin m → ℝ)) v (mem_univ v)) := by
  have hg : IsOpenEmbedding (translationMap m v) := (Homeomorph.addLeft v).isOpenEmbedding
  have h0 : translationMap m v 0 = v := add_zero v
  have hsrc : v ∈ (hg.toOpenPartialHomeomorph (translationMap m v)).symm.source := by
    change v ∈ (hg.toOpenPartialHomeomorph (translationMap m v)).target
    rw [hg.toOpenPartialHomeomorph_target]
    exact ⟨0, h0⟩
  have key : ∀ (y : Fin m → ℝ) (_ : translationMap m v 0 = y)
      (hm : MapsTo (translationMap m v) ({0}ᶜ : Set (Fin m → ℝ)) ({y}ᶜ : Set (Fin m → ℝ)))
      (hy : y ∈ (hg.toOpenPartialHomeomorph (translationMap m v)).symm.source),
      relativeEquivChains (TopCat.of (Fin m → ℝ)) ({y}ᶜ : Set (Fin m → ℝ)) m
        (chartLocalClass m (hg.toOpenPartialHomeomorph (translationMap m v)).symm y hy) =
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin m → ℝ)) ({y}ᶜ : Set (Fin m → ℝ))
        (translationMap m v) hm).homologyMap m (localStandardClass m) := by
    intro y hy
    subst hy
    intro hm hy
    exact relativeEquivChains_chartLocalClass m (translationMap m v) hg hm hy
  refine (key v h0 (mapsTo_translationMap m v) hsrc).symm.trans ?_
  refine congrArg _ (chartLocalClass_congr_centeredChart m _ _ v hsrc (mem_univ v) ?_)
  have hinv (w : Fin m → ℝ) :
      (hg.toOpenPartialHomeomorph (translationMap m v)).symm w = -v + w := by
    have h := hg.toOpenPartialHomeomorph_left_inv (translationMap m v) (x := -v + w)
    have e : translationMap m v (-v + w) = w := add_neg_cancel_left v w
    rwa [e] at h
  refine OpenPartialHomeomorph.ext _ _ (fun y => ?_) (fun z => ?_) ?_
  · rw [centeredChart_apply, centeredChart_apply, hinv, hinv]
    change -v + y - (-v + v) = y - v
    abel
  · rw [centeredChart_symm_apply, centeredChart_symm_apply, hinv, neg_add_cancel, add_zero]
    change v + z = z + v
    exact add_comm _ _
  · change (hg.toOpenPartialHomeomorph (translationMap m v)).target = univ
    rw [hg.toOpenPartialHomeomorph_target, range_eq_univ]
    exact (Homeomorph.addLeft v).surjective

section Frame

variable {L : Type} [TopologicalSpace L] {m k : ℕ}

structure ProductFrame (ι : L → Fin (m + k) → ℝ) where
  base : (Fin m → ℝ) → L
  isOpenEmbedding_base : IsOpenEmbedding base
  total : (Fin m → ℝ) × (Fin k → ℝ) → Fin (m + k) → ℝ
  isOpenEmbedding_total : IsOpenEmbedding total
  total_zero : ∀ u, total (u, 0) = ι (base u)

variable {ι : L → Fin (m + k) → ℝ}

structure ProductFrame.Compatible (p q : ProductFrame ι) (u u' : Fin m → ℝ) where
  baseChange : C(Fin m → ℝ, Fin m → ℝ)
  fiberChange : C((Fin m → ℝ) × (Fin k → ℝ), Fin k → ℝ)
  baseChange_zero : baseChange 0 = 0
  punctureMap_baseChange : PunctureMap baseChange
  punctureMap_fiberChange : PunctureMap (fiberSlice fiberChange 0)
  localDegree_fiberChange : localDegree (fiberSlice fiberChange 0) punctureMap_fiberChange = 1
  base_eq : ∀ᶠ v in 𝓝 0, p.base (u + v) = q.base (u' + baseChange v)
  total_eq : ∀ᶠ z in 𝓝 0,
    p.total (u + z.1, z.2) = q.total (u' + baseChange z.1, fiberChange z)

def leftCoordinates (m k : ℕ) : C(Fin (m + k) → ℝ, Fin m → ℝ) :=
  ⟨fun z i => z (Fin.castAdd k i), continuous_pi fun i => continuous_apply (Fin.castAdd k i)⟩

def rightCoordinates (m k : ℕ) : C(Fin (m + k) → ℝ, Fin k → ℝ) :=
  ⟨fun z j => z (Fin.natAdd m j), continuous_pi fun j => continuous_apply (Fin.natAdd m j)⟩

def splitCoordinatesMap (m k : ℕ) : C(Fin (m + k) → ℝ, (Fin m → ℝ) × (Fin k → ℝ)) :=
  (leftCoordinates m k).prodMk (rightCoordinates m k)

theorem splitCoordinatesMap_injective (m k : ℕ) :
    Function.Injective (splitCoordinatesMap m k) := by
  intro a b h
  refine funext fun i => ?_
  induction i using Fin.addCases with
  | left i => exact congrFun (congrArg Prod.fst h) i
  | right j => exact congrFun (congrArg Prod.snd h) j

theorem splitCoordinatesMap_zero (m k : ℕ) : splitCoordinatesMap m k 0 = 0 := rfl

namespace ProductFrame

variable (p : ProductFrame ι)

def germ (u : Fin m → ℝ) (z : Fin (m + k) → ℝ) : Fin (m + k) → ℝ :=
  p.total (u + leftCoordinates m k z, rightCoordinates m k z) - p.total (u, 0)

theorem continuous_germ :
    Continuous fun a : (Fin m → ℝ) × (Fin (m + k) → ℝ) => p.germ a.1 a.2 := by
  have h := p.isOpenEmbedding_total.continuous
  exact (h.comp ((continuous_fst.add ((leftCoordinates m k).continuous.comp continuous_snd)).prodMk
    ((rightCoordinates m k).continuous.comp continuous_snd))).sub
    (h.comp (continuous_fst.prodMk continuous_const))

theorem germ_eq_zero_iff (u : Fin m → ℝ) (z : Fin (m + k) → ℝ) : p.germ u z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h' := p.isOpenEmbedding_total.injective (sub_eq_zero.mp h)
    refine splitCoordinatesMap_injective m k
      (Prod.ext ?_ (show rightCoordinates m k z = 0 from congrArg Prod.snd h'))
    have h1 : u + leftCoordinates m k z = u := congrArg Prod.fst h'
    exact add_eq_left.mp h1
  · rintro rfl
    change p.total (u + leftCoordinates m k 0, rightCoordinates m k 0) - p.total (u, 0) = 0
    rw [show leftCoordinates m k 0 = 0 from rfl, show rightCoordinates m k 0 = 0 from rfl,
      add_zero, sub_self]

theorem isPunctureGerm_germ (u : Fin m → ℝ) : IsPunctureGerm (p.germ u) :=
  ⟨1, one_pos, (p.continuous_germ.comp (continuous_const.prodMk continuous_id)).continuousOn,
    fun z _ => p.germ_eq_zero_iff u z⟩

def sign (u : Fin m → ℝ) : ℤ := germDegree (p.germ u)

theorem sign_eq_sign_zero (u : Fin m → ℝ) : p.sign u = p.sign 0 := by
  have h (v : Fin m → ℝ) : IsPunctureGermOn (p.germ v) 1 :=
    ⟨one_pos, (p.continuous_germ.comp (continuous_const.prodMk continuous_id)).continuousOn,
      fun z _ => p.germ_eq_zero_iff v z⟩
  unfold sign
  rw [germDegree_eq_localDegree_germMap (h u), germDegree_eq_localDegree_germMap (h 0)]
  refine (localDegree_eq_of_homotopy _ _
    { toFun := fun a => p.germ ((a.1 : ℝ) • u) (ballRetraction (m + k) 1 one_pos a.2)
      continuous_toFun := p.continuous_germ.comp
        (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk
          ((ballRetraction (m + k) 1 one_pos).continuous.comp continuous_snd))
      map_zero_left := fun z => by
        change p.germ (((0 : unitInterval) : ℝ) • u) _ = p.germ 0 _
        rw [Set.Icc.coe_zero, zero_smul]
      map_one_left := fun z => by
        change p.germ (((1 : unitInterval) : ℝ) • u) _ = p.germ u _
        rw [Set.Icc.coe_one, one_smul] } fun t z hz e => ?_).symm
  exact punctureMap_ballRetraction (m + k) 1 one_pos hz ((p.germ_eq_zero_iff _ _).mp e)

theorem sign_mul_self (u : Fin m → ℝ) : p.sign u * p.sign u = 1 := by
  have hc : Continuous (p.germ u) :=
    p.continuous_germ.comp (continuous_const.prodMk continuous_id)
  have hinj : Function.Injective (p.germ u) := by
    intro a b h
    have h' := p.isOpenEmbedding_total.injective (sub_left_inj.mp h)
    refine splitCoordinatesMap_injective m k (Prod.ext ?_
      (show rightCoordinates m k a = rightCoordinates m k b from congrArg Prod.snd h'))
    exact add_left_cancel (congrArg Prod.fst h' :)
  have ho : IsOpenMap (p.germ u) := by
    intro U hU
    have h := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl hc.continuousOn
      hinj.injOn hU
    exact h
  have hoe : IsOpenEmbedding (p.germ u) := .of_continuous_injective_isOpenMap hc hinj ho
  exact germDegree_mul_self (hoe.toOpenPartialHomeomorph (p.germ u)) (mem_univ _)
    ((p.germ_eq_zero_iff u 0).mpr rfl)

def shiftedBase (u : Fin m → ℝ) : C(Fin m → ℝ, L) :=
  ⟨fun v => p.base (u + v),
    p.isOpenEmbedding_base.continuous.comp (continuous_const.add continuous_id)⟩

theorem mapsTo_shiftedBase (u : Fin m → ℝ) :
    MapsTo (p.shiftedBase u) ({0}ᶜ : Set (Fin m → ℝ)) ({p.base u}ᶜ : Set L) := by
  intro v hv e
  have h : u + v = u := p.isOpenEmbedding_base.injective (e : p.base (u + v) = p.base u)
  exact hv (add_eq_left.mp h)

end ProductFrame

end Frame

section Change

variable {L : Type} [TopologicalSpace L] {m k : ℕ} {ι : L → Fin (m + k) → ℝ}

theorem ProductFrame.sign_eq_of_transition {p q : ProductFrame ι} {u u' : Fin m → ℝ}
    (τ : C(Fin m → ℝ, Fin m → ℝ)) (γ : C((Fin m → ℝ) × (Fin k → ℝ), Fin k → ℝ))
    (hτ0 : τ 0 = 0) (hτ : PunctureMap τ) (hγ : PunctureMap (fiberSlice γ 0))
    (hbase : ∀ᶠ v in 𝓝 0, p.base (u + v) = q.base (u' + τ v))
    (htotal : ∀ᶠ z in 𝓝 0, p.total (u + z.1, z.2) = q.total (u' + τ z.1, γ z)) :
    p.sign u = q.sign u' * (localDegree τ hτ * localDegree (fiberSlice γ 0) hγ) := by
  have hb := punctureMap_blockMap hτ hγ
  have hb0 : p.base u = q.base u' := by
    have e := hbase.self_of_nhds
    rwa [add_zero, hτ0, add_zero] at e
  have h0γ : γ (0, 0) = 0 := by
    have e := htotal.self_of_nhds
    change p.total (u + 0, 0) = q.total (u' + τ 0, γ (0, 0)) at e
    rw [add_zero, hτ0, add_zero, p.total_zero, hb0, ← q.total_zero] at e
    exact (congrArg Prod.snd (q.isOpenEmbedding_total.injective e)).symm
  have hg : IsPunctureGerm (blockMap τ γ) := by
    refine ⟨1, one_pos, (blockMap τ γ).continuous.continuousOn,
      fun z _ => ⟨fun h => by_contra fun hz => hb hz h, fun hz => ?_⟩⟩
    subst hz
    change Fin.append (τ 0) (γ (0, 0)) = 0
    exact (append_eq_zero_iff _ _).mpr ⟨hτ0, h0γ⟩
  have hdeg : germDegree (blockMap τ γ) =
      localDegree τ hτ * localDegree (fiberSlice γ 0) hγ := by
    rw [germDegree_eq_localDegree (blockMap τ γ) hb (.of_forall fun _ => rfl) hg,
      localDegree_blockMap _ _ hτ hγ]
  have h := (isPunctureGerm_comp (q.isPunctureGerm_germ u') hg)
  have e : p.germ u =ᶠ[𝓝 0] q.germ u' ∘ blockMap τ γ := by
    have h0 : p.total (u, 0) = q.total (u', 0) := by
      rw [p.total_zero, q.total_zero, hb0]
    have hz : Tendsto (splitCoordinatesMap m k) (𝓝 0) (𝓝 0) :=
      (splitCoordinatesMap m k).continuous.tendsto' 0 0 (splitCoordinatesMap_zero m k)
    filter_upwards [hz.eventually htotal] with z hz
    change p.total (u + leftCoordinates m k z, rightCoordinates m k z) - p.total (u, 0) =
      q.total (u' + leftCoordinates m k (blockMap τ γ z),
        rightCoordinates m k (blockMap τ γ z)) - q.total (u', 0)
    have h1 : leftCoordinates m k (blockMap τ γ z) =
        τ (leftCoordinates m k z) := funext fun i => Fin.append_left _ _ i
    have h2 : rightCoordinates m k (blockMap τ γ z) =
        γ (splitCoordinatesMap m k z) := funext fun j => Fin.append_right _ _ j
    rw [h1, h2, h0]
    exact congrArg (· - q.total (u', 0)) hz
  unfold ProductFrame.sign
  rw [germDegree_congr (p.isPunctureGerm_germ u) e, h.2, hdeg]

theorem ProductFrame.Compatible.sign_eq {p q : ProductFrame ι} {u u' : Fin m → ℝ}
    (c : p.Compatible q u u') :
    p.sign u = q.sign u' * localDegree c.baseChange c.punctureMap_baseChange := by
  rw [ProductFrame.sign_eq_of_transition c.baseChange c.fiberChange c.baseChange_zero
    c.punctureMap_baseChange c.punctureMap_fiberChange c.base_eq c.total_eq,
    c.localDegree_fiberChange, mul_one]

end Change

section Classes

variable {L : Type} [TopologicalSpace L] {m k : ℕ} {ι : L → Fin (m + k) → ℝ}

namespace ProductFrame

variable (p : ProductFrame ι)

def classAt (u : Fin m → ℝ) (x : L) (h : p.base u = x) :
    Relative.Homology ℤ ({x}ᶜ : Set L) m :=
  (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin m → ℝ)) ({x}ᶜ : Set L) (p.shiftedBase u)
    (h ▸ p.mapsTo_shiftedBase u)).homologyMap m (localStandardClass m)

def baseMap : C(Fin m → ℝ, L) := ⟨p.base, p.isOpenEmbedding_base.continuous⟩

theorem mapsTo_baseMap (u : Fin m → ℝ) (x : L) (h : p.base u = x) :
    MapsTo p.baseMap ({u}ᶜ : Set (Fin m → ℝ)) ({x}ᶜ : Set L) :=
  fun _ hv e => hv (p.isOpenEmbedding_base.injective (Eq.trans e h.symm))

theorem classAt_eq_push (u : Fin m → ℝ) (x : L) (h : p.base u = x) :
    p.classAt u x h =
      (Relative.inducedMap ℤ ({u}ᶜ : Set (Fin m → ℝ)) ({x}ᶜ : Set L) p.baseMap
        (p.mapsTo_baseMap u x h)).homologyMap m
        ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin m → ℝ)) ({u}ᶜ : Set (Fin m → ℝ))
          (translationMap m u) (mapsTo_translationMap m u)).homologyMap m
          (localStandardClass m)) := by
  exact relativeInducedMap_comp (translationMap m u) p.baseMap (mapsTo_translationMap m u)
    (p.mapsTo_baseMap u x h) m _ |>.symm

theorem classAt_generator [T2Space L] (u : Fin m → ℝ) (x : L) (h : p.base u = x) :
    ∃ e : Relative.Homology ℤ ({x}ᶜ : Set L) m ≃ₗ[ℤ] ℤ, e (p.classAt u x h) = 1 := by
  have hpre : ({u}ᶜ : Set (Fin m → ℝ)) = p.baseMap ⁻¹' ({x}ᶜ : Set L) := by
    ext v
    refine ⟨fun hv => p.mapsTo_baseMap u x h hv, fun hv e => hv ?_⟩
    exact (congrArg p.base e).trans h
  have hcov : range p.baseMap ∪ ({x}ᶜ : Set L) = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y = x
    · exact Or.inl ⟨u, h.trans hy.symm⟩
    · exact Or.inr hy
  let σ := (Relative.inducedMap ℤ ({u}ᶜ : Set (Fin m → ℝ)) ({x}ᶜ : Set L) p.baseMap
    (p.mapsTo_baseMap u x h)).homologyEquiv (relativeExcision_of_preimage p.baseMap hpre _
      isOpen_compl_singleton p.isOpenEmbedding_base hcov) m
  refine ⟨σ.symm.trans (orientedChainCoordinateOfEuclidean m u), ?_⟩
  rw [p.classAt_eq_push u x h, translationClass_eq_chartLocalClass]
  change orientedChainCoordinateOfEuclidean m u (σ.symm (σ _)) = 1
  rw [σ.symm_apply_apply]
  exact orientedChainCoordinateOfEuclidean_class m u

end ProductFrame

end Classes

section Orientation

variable {L : Type} [TopologicalSpace L] {m k : ℕ} {ι : L → Fin (m + k) → ℝ}

theorem ProductFrame.classAt_eq_of_baseChange {p q : ProductFrame ι} {u u' : Fin m → ℝ}
    (τ : C(Fin m → ℝ, Fin m → ℝ)) (hτ : PunctureMap τ)
    (hbase : ∀ᶠ v in 𝓝 0, p.base (u + v) = q.base (u' + τ v)) (x : L) (h : p.base u = x)
    (h' : q.base u' = x) :
    p.classAt u x h = localDegree τ hτ • q.classAt u' x h' := by
  obtain ⟨r, hr, he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hbase
  have hρ := punctureMap_ballRetraction m r hr
  have hsub (p : ProductFrame ι) (u : Fin m → ℝ) (h : p.base u = x) :
      MapsTo (p.shiftedBase u) ({0}ᶜ : Set (Fin m → ℝ)) ({x}ᶜ : Set L) :=
    h ▸ p.mapsTo_shiftedBase u
  have hstd : p.classAt u x h =
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin m → ℝ)) ({x}ᶜ : Set L)
        ((p.shiftedBase u).comp (ballRetraction m r hr)) ((hsub p u h).comp hρ)).homologyMap m
        (localStandardClass m) := by
    let T : ContinuousMap.Homotopy (p.shiftedBase u)
        ((p.shiftedBase u).comp (ballRetraction m r hr)) :=
      (ContinuousMap.Homotopy.refl (p.shiftedBase u)).comp (ballRetractionHomotopy m r hr)
    exact relative_homologyMap_eq_of_homotopy T ({0}ᶜ : Set (Fin m → ℝ)) ({x}ᶜ : Set L)
      (hsub p u h) ((hsub p u h).comp hρ)
      (fun t v hv => hsub p u h (ballRetractionHomotopy_ne_zero hr t hv)) m _
  have e : (p.shiftedBase u).comp (ballRetraction m r hr) =
      (q.shiftedBase u').comp (τ.comp (ballRetraction m r hr)) := by
    refine ContinuousMap.ext fun v => he ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_ballRetraction_le hr v
  have hcomp := hτ.comp hρ
  have hdeg : localDegree (τ.comp (ballRetraction m r hr)) hcomp =
      localDegree τ hτ := by
    rw [localDegree_comp _ _ hτ hρ, localDegree_ballRetraction, mul_one]
  have hsplit := relativeInducedMap_comp (τ.comp (ballRetraction m r hr))
    (q.shiftedBase u') hcomp (hsub q u' h') m (localStandardClass m)
  have hsmul : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin m → ℝ)) ({0}ᶜ : Set (Fin m → ℝ))
      (τ.comp (ballRetraction m r hr)) hcomp).homologyMap m (localStandardClass m) =
      localDegree τ hτ • localStandardClass m :=
    (punctureHomologyMap_eq_localDegree_smul _ hcomp (localStandardClass m)).trans
      (congrArg (· • localStandardClass m) hdeg)
  have h1 := hsplit.symm.trans ((congrArg ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin m → ℝ))
    ({x}ᶜ : Set L) (q.shiftedBase u') (hsub q u' h')).homologyMap m) hsmul).trans
    (map_zsmul _ _ _))
  rw [hstd]
  refine Eq.trans ?_ h1
  congr 3

theorem ProductFrame.Compatible.classAt_eq {p q : ProductFrame ι} {u u' : Fin m → ℝ}
    (c : p.Compatible q u u') (x : L) (h : p.base u = x) (h' : q.base u' = x) :
    p.classAt u x h =
      localDegree c.baseChange c.punctureMap_baseChange • q.classAt u' x h' :=
  ProductFrame.classAt_eq_of_baseChange c.baseChange c.punctureMap_baseChange c.base_eq x h h'

theorem ProductFrame.Compatible.sign_smul_classAt_eq {p q : ProductFrame ι} {u u' : Fin m → ℝ}
    (c : p.Compatible q u u') (x : L) (h : p.base u = x) (h' : q.base u' = x) :
    p.sign u • p.classAt u x h = q.sign u' • q.classAt u' x h' := by
  rw [c.classAt_eq x h h', smul_smul]
  refine congrArg (· • q.classAt u' x h') ?_
  have hp := p.sign_mul_self u
  have hq := q.sign_mul_self u'
  rw [c.sign_eq] at hp ⊢
  set d := localDegree c.baseChange c.punctureMap_baseChange
  have hd : d * d = 1 := by
    have e : q.sign u' * d * (q.sign u' * d) = q.sign u' * q.sign u' * (d * d) := by ring
    rw [e, hq, one_mul] at hp
    exact hp
  rw [mul_assoc, hd, mul_one]

theorem exists_orientation_of_productFrames [T2Space L] [ChartedSpace (Fin m → ℝ) L]
    (F : Set (ProductFrame ι)) (hcover : ∀ x, ∃ p ∈ F, ∃ u, p.base u = x)
    (hF : ∀ p ∈ F, ∀ q ∈ F, ∀ u u', p.base u = q.base u' → Nonempty (p.Compatible q u u')) :
    ∃ o : ∀ x : L, Relative.Homology ℤ ({x}ᶜ : Set L) m,
      CompatibleLocalClasses m o ∧
      (∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set L) m ≃ₗ[ℤ] ℤ, e (o x) = 1) ∧
      ∀ p ∈ F, ∀ u x (h : p.base u = x), o x = p.sign u • p.classAt u x h := by
  choose P hP U hU using hcover
  let o : ∀ x : L, Relative.Homology ℤ ({x}ᶜ : Set L) m :=
    fun x => (P x).sign (U x) • (P x).classAt (U x) x (hU x)
  have ho (p : ProductFrame ι) (hp : p ∈ F) (u : Fin m → ℝ) (x : L) (h : p.base u = x) :
      o x = p.sign u • p.classAt u x h := by
    obtain ⟨c⟩ := hF (P x) (hP x) p hp (U x) u ((hU x).trans h.symm)
    exact c.sign_smul_classAt_eq x (hU x) h
  refine ⟨o, fun x => ?_, fun x => ?_, ho⟩
  · set p := P x with hp
    have hpF : p ∈ F := hP x
    refine ⟨range p.base, p.isOpenEmbedding_base.isOpen_range.mem_nhds ⟨U x, hU x⟩,
      fun C hC hCc => ?_⟩
    have hK : IsCompact (p.base ⁻¹' C) :=
      p.isOpenEmbedding_base.isInducing.isCompact_preimage' hCc hC
    have hmaps : MapsTo p.baseMap (p.base ⁻¹' C)ᶜ Cᶜ := fun _ hv => hv
    let b₀ := ManifoldCompactSupport.Cycles.realChartCompactSupportClass m
      (X := TopCat.of (Fin m → ℝ)) (OpenPartialHomeomorph.refl (Fin m → ℝ)) (p.base ⁻¹' C) hK
      (subset_univ _)
    refine ⟨p.sign 0 • (Relative.inducedMap ℤ (p.base ⁻¹' C)ᶜ Cᶜ p.baseMap hmaps).homologyMap m
      (relativeEquivChains (TopCat.of (Fin m → ℝ)) (p.base ⁻¹' C)ᶜ m b₀), fun y hy => ?_⟩
    obtain ⟨v, rfl⟩ := hC hy
    have hv : v ∈ p.base ⁻¹' C := hy
    rw [map_zsmul, ho p hpF v _ rfl, p.sign_eq_sign_zero v]
    refine congrArg (p.sign 0 • ·) ?_
    have hid : MapsTo (ContinuousMap.id (Fin m → ℝ)) (p.base ⁻¹' C)ᶜ ({v}ᶜ : Set (Fin m → ℝ)) :=
      fun w hw (e : w = v) => hw (e ▸ hv)
    have hres : (Relative.inducedMap ℤ (p.base ⁻¹' C)ᶜ ({v}ᶜ : Set (Fin m → ℝ))
        (ContinuousMap.id _) hid).homologyMap m
        (relativeEquivChains (TopCat.of (Fin m → ℝ)) (p.base ⁻¹' C)ᶜ m b₀) =
        relativeEquivChains (TopCat.of (Fin m → ℝ)) ({v}ᶜ : Set (Fin m → ℝ)) m
          (chartLocalClass m (OpenPartialHomeomorph.refl (Fin m → ℝ)) v (mem_univ v)) := by
      refine (relativeEquivChains_natural (𝟙 (TopCat.of (Fin m → ℝ))) hid m b₀).symm.trans ?_
      refine congrArg _ ?_
      refine Eq.trans ?_ (chartLocalClass_eq_coordinate m
        (OpenPartialHomeomorph.refl (Fin m → ℝ)) v (mem_univ v)).symm
      exact ManifoldCompactSupport.Cycles.realChartCompactSupportClass_atPoint m
        (X := TopCat.of (Fin m → ℝ)) (OpenPartialHomeomorph.refl (Fin m → ℝ)) (p.base ⁻¹' C) hK
        (subset_univ _) v hv
    rw [p.classAt_eq_push v _ rfl, translationClass_eq_chartLocalClass, ← hres]
    have h1 := relativeInducedMap_comp p.baseMap (ContinuousMap.id L) hmaps
      (show MapsTo (ContinuousMap.id L) Cᶜ ({p.base v}ᶜ : Set L) from
        fun z hz (e : z = p.base v) => hz (e ▸ hy)) m
      (relativeEquivChains (TopCat.of (Fin m → ℝ)) (p.base ⁻¹' C)ᶜ m b₀)
    have h2 := relativeInducedMap_comp (ContinuousMap.id (Fin m → ℝ)) p.baseMap hid
      (p.mapsTo_baseMap v _ rfl) m
      (relativeEquivChains (TopCat.of (Fin m → ℝ)) (p.base ⁻¹' C)ᶜ m b₀)
    exact h1.trans h2.symm
  · obtain ⟨e, he⟩ := (P x).classAt_generator (U x) x (hU x)
    have hs := (P x).sign_mul_self (U x)
    refine ⟨e.trans (LinearEquiv.smulOfUnit (Units.mkOfMulEqOne _ _ hs)), ?_⟩
    change (P x).sign (U x) • e (o x) = 1
    change (P x).sign (U x) • e ((P x).sign (U x) • (P x).classAt (U x) x (hU x)) = 1
    rw [map_zsmul, he, smul_eq_mul, smul_eq_mul, mul_one, hs]

end Orientation

end Novikov
