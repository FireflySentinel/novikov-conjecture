module

public import Novikov.SmoothCobordism.Whitney.ArcData
public import Novikov.SmoothCobordism.Whitney.ArcExist
public import Novikov.SmoothCobordism.Whitney.IsotopyOps
public import Novikov.SmoothCobordism.Whitney.KervaireAux
public import Novikov.SmoothCobordism.Whitney.ModelCancel
public import Novikov.SmoothCobordism.Whitney.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

variable {EV EM EN : Type*}
  [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]

section Lemma610

variable {V M : Type*} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
  [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]

theorem injective_fundamentalGroup_complement (h5 : 5 ≤ finrank ℝ EV)
    (hcodim : finrank ℝ EM + 3 ≤ finrank ℝ EV) {i : M → V}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ i) (hic : IsClosed (range i))
    (v : ↥(range i)ᶜ) :
    Injective (FundamentalGroup.map (complementInclusion (range i)) v) := by
  have : Nonempty V := ⟨v.1⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · have hv : ∀ x : V, x ∈ (range i)ᶜ := fun x ⟨m, _⟩ => IsEmpty.false m
    set back : C(V, ↥(range i)ᶜ) := ⟨fun x => ⟨x, hv x⟩, continuous_id.subtype_mk _⟩ with hback
    refine Function.LeftInverse.injective (g := fun p : FundamentalGroup V v.1 =>
      FundamentalGroup.map back v.1 p) fun p => ?_
    obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p)
    have hp : p = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) := by
      rw [hℓ]
    rw [hp]
    rfl
  have : T2Space M := hi.isEmbedding.t2Space
  have : SecondCountableTopology M := hi.isEmbedding.secondCountableTopology
  obtain ⟨A⟩ := nonempty_ambient EV V
  obtain ⟨AM⟩ := nonempty_ambient EM M
  exact injective_fundamentalGroup_compl A AM hi.contMDiff hic (by omega) (by omega) v

end Lemma610

section Theorem66

variable {V M N : Type*} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
  [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
  {i : M → V} {j : N → V} {γ : ℝ → M} {γ' : ℝ → N}

omit [FiniteDimensional ℝ EV] [T2Space V] [SecondCountableTopology V]
  [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem isSmoothSheet_of_isSmoothEmbedding {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {f : X → V} (h : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, EV) ∞ f) : IsSmoothSheet E EV f :=
  ⟨h.contMDiff, h.isEmbedding, h.isImmersion.mfderiv_injective (by simp)⟩

theorem exists_model_chart
    (hdim : finrank ℝ EV = finrank ℝ EM + finrank ℝ EN) (h5 : 5 ≤ finrank ℝ EV)
    (h3 : 3 ≤ finrank ℝ EN)
    (hi : IsSmoothSheet EM EV i) (hic : IsClosed (range i))
    (hj : IsSmoothSheet EN EV j) (hjc : IsClosed (range j))
    (htr : IsTransverse EM EN 𝓘(ℝ, EV) i j)
    (hπ : finrank ℝ EM = 1 ∨ finrank ℝ EM = 2 →
      ∀ v : ↥(range j)ᶜ, Injective (FundamentalGroup.map (complementInclusion (range j)) v))
    (e : (EM × EN) ≃L[ℝ] EV) (oM : ManifoldOrientation EM M)
    (oN : NormalOrientation EN 𝓘(ℝ, EV) j)
    (hγ : IsEmbeddedArc EM γ) (hγ' : IsEmbeddedArc EN γ')
    (h01 : i (γ 0) = j (γ' 1)) (h10 : i (γ 1) = j (γ' 0))
    (hmiss : ∀ t ∈ Ioo (0 : ℝ) 1, i (γ t) ∉ range j)
    (hmiss' : ∀ t ∈ Ioo (0 : ℝ) 1, j (γ' t) ∉ range i)
    (hsign : intersectionSign e oM oN i (γ 0) (γ' 1) =
      -intersectionSign e oM oN i (γ 1) (γ' 0))
    (hnull : (arcLoop hi.isEmbedding.continuous hj.isEmbedding.continuous hγ.contMDiff.continuous
      hγ'.contMDiff.continuous h01 h10).Homotopic (Path.refl _)) :
    ∃ (U : Set (ℝ × ℝ))
      (φ : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (finrank ℝ EM - 1)) ×
        EuclideanSpace ℝ (Fin (finrank ℝ EN - 1)) → V)
      (ψ : V → (ℝ × ℝ) × EuclideanSpace ℝ (Fin (finrank ℝ EM - 1)) ×
        EuclideanSpace ℝ (Fin (finrank ℝ EN - 1))),
      IsOpen U ∧ {z : ℝ × ℝ | 0 ≤ z.2 ∧ z.2 ≤ 1 - z.1 ^ 2} ⊆ U ∧
      IsChartEmbedding (EV := EV) φ ψ (U ×ˢ univ) ∧
      (∀ z ∈ U ×ˢ univ, φ z ∈ range i ↔ z.1.2 = 0 ∧ z.2.2 = 0) ∧
      (∀ z ∈ U ×ˢ univ, φ z ∈ range j ↔ z.1.2 = 1 - z.1.1 ^ 2 ∧ z.2.1 = 0) ∧
      φ ((-1, 0), 0, 0) = i (γ 0) ∧ φ ((1, 0), 0, 0) = i (γ 1) := by
  have : Nonempty V := ⟨i (γ 0)⟩
  have : Nonempty M := ⟨γ 0⟩
  have : Nonempty N := ⟨γ' 0⟩
  have : T2Space M := hi.isEmbedding.t2Space
  have : SecondCountableTopology M := hi.isEmbedding.secondCountableTopology
  have : T2Space N := hj.isEmbedding.t2Space
  have : SecondCountableTopology N := hj.isEmbedding.secondCountableTopology
  have hEM : finrank ℝ EM = finrank ℝ EM - 1 + 1 := by
    have h0 : 0 < finrank ℝ EM := by
      have h := hγ.mfderiv_ne 0 ⟨le_rfl, zero_le_one⟩
      refine Module.finrank_pos_iff.mpr (not_subsingleton_iff_nontrivial.mp fun hs => h ?_)
      exact ContinuousLinearMap.ext fun x => @Subsingleton.elim EM hs _ _
    omega
  have hEN : finrank ℝ EN = finrank ℝ EN - 1 + 1 := by omega
  obtain ⟨A⟩ := nonempty_ambient EV V
  obtain ⟨AM⟩ := nonempty_ambient EM M
  obtain ⟨AN⟩ := nonempty_ambient EN N
  obtain ⟨D, hDl, hDr⟩ := exists_sheetData (r := finrank ℝ EM - 1) (s := finrank ℝ EN - 1) hi hj
    htr hdim hEM hEN hγ hγ' h01 h10 hmiss hmiss'
  have e1 : D.tubeLeft (-1, 0) = γ 0 := by
    rw [hDl]
    norm_num
  have e2 : D.tubeLeft (1, 0) = γ 1 := by
    rw [hDl]
    norm_num
  have e3 : D.tubeRight (-1, 0) = γ' 1 := by
    rw [hDr]
    norm_num
  have e4 : D.tubeRight (1, 0) = γ' 0 := by
    rw [hDr]
    norm_num
  have hπ' : ∀ v : ↥(range j)ᶜ, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range j)ᶜ, V)) v) := by
    intro v
    by_cases h : finrank ℝ EM = 1 ∨ finrank ℝ EM = 2
    · exact hπ h v
    · exact injective_fundamentalGroup_compl A AN hj.contMDiff hjc (by omega) (by omega) v
  obtain ⟨U, φ, ψ, hU, hD, hc, hA, hB, hp, hq⟩ := exists_chart A AM (by omega) D e oM oN
    (by rw [e1, e2, e3, e4]; exact hsign) hic hjc (by omega) hEM hEN hπ' (by
      refine ⟨_, _, hnull, fun t => ?_⟩
      have h0 := t.2.1
      have h1 := t.2.2
      rw [arcLoop, Path.trans_apply]
      split_ifs with h
      · change i (γ (2 * (t : ℝ))) = i (D.tubeLeft (4 * t - 1, 0))
        rw [hDl]
        congr 2
        ring
      · change j (γ' (2 * (t : ℝ) - 1)) = j (D.tubeRight (3 - 4 * t, 0))
        rw [hDr]
        congr 2
        ring)
  exact ⟨U, φ, ψ, hU, hD, hc, hA, hB, hp.trans (congrArg i e1), hq.trans (congrArg i e2)⟩

theorem exists_standardModel
    (hdim : finrank ℝ EV = finrank ℝ EM + finrank ℝ EN) (h5 : 5 ≤ finrank ℝ EV)
    (h3 : 3 ≤ finrank ℝ EN)
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ i) (hic : IsClosed (range i))
    (hj : Manifold.IsSmoothEmbedding 𝓘(ℝ, EN) 𝓘(ℝ, EV) ∞ j) (hjc : IsClosed (range j))
    (htr : IsTransverse EM EN 𝓘(ℝ, EV) i j)
    (hπ : finrank ℝ EM = 1 ∨ finrank ℝ EM = 2 →
      ∀ v : ↥(range j)ᶜ, Injective (FundamentalGroup.map (complementInclusion (range j)) v))
    (e : (EM × EN) ≃L[ℝ] EV) (oM : ManifoldOrientation EM M) (oN : NormalOrientation EN 𝓘(ℝ, EV) j)
    (hγ : IsEmbeddedArc EM γ) (hγ' : IsEmbeddedArc EN γ')
    (h01 : i (γ 0) = j (γ' 1)) (h10 : i (γ 1) = j (γ' 0))
    (hmiss : ∀ t ∈ Ioo (0 : ℝ) 1, i (γ t) ∉ range j)
    (hmiss' : ∀ t ∈ Ioo (0 : ℝ) 1, j (γ' t) ∉ range i)
    (hsign : intersectionSign e oM oN i (γ 0) (γ' 1) =
      -intersectionSign e oM oN i (γ 1) (γ' 0))
    (hnull : (arcLoop hi.isEmbedding.continuous hj.isEmbedding.continuous hγ.contMDiff.continuous
      hγ'.contMDiff.continuous h01 h10).Homotopic (Path.refl _)) :
    ∃ (W : Opens ((ℝ × ℝ) × EuclideanSpace ℝ (Fin (finrank ℝ EM - 1)) ×
          EuclideanSpace ℝ (Fin (finrank ℝ EN - 1))))
      (U : Opens (ℝ × ℝ)) (φ : W → V),
      (∀ z, z ∈ W ↔ z.1 ∈ U) ∧
      {z : ℝ × ℝ | 0 ≤ z.2 ∧ z.2 ≤ 1 - z.1 ^ 2} ⊆ U ∧
      IsSmoothOpenEmbedding
        𝓘(ℝ, (ℝ × ℝ) × EuclideanSpace ℝ (Fin (finrank ℝ EM - 1)) ×
          EuclideanSpace ℝ (Fin (finrank ℝ EN - 1))) 𝓘(ℝ, EV) φ ∧
      (∀ z : W, φ z ∈ range i ↔ z.1.1.2 = 0 ∧ z.1.2.2 = 0) ∧
      (∀ z : W, φ z ∈ range j ↔ z.1.1.2 = 1 - z.1.1.1 ^ 2 ∧ z.1.2.1 = 0) ∧
      (∀ h : ((-1, 0), 0, 0) ∈ W, φ ⟨((-1, 0), 0, 0), h⟩ = i (γ 0)) ∧
      ∀ h : ((1, 0), 0, 0) ∈ W, φ ⟨((1, 0), 0, 0), h⟩ = i (γ 1) := by
  obtain ⟨U, φ, ψ, hU, hD, hc, hA, hB, hp, hq⟩ := exists_model_chart hdim h5 h3
    (isSmoothSheet_of_isSmoothEmbedding hi) hic (isSmoothSheet_of_isSmoothEmbedding hj) hjc htr
    hπ e oM oN hγ hγ' h01 h10 hmiss hmiss' hsign hnull
  set W : Opens ((ℝ × ℝ) × EuclideanSpace ℝ (Fin (finrank ℝ EM - 1)) ×
    EuclideanSpace ℝ (Fin (finrank ℝ EN - 1))) := ⟨U ×ˢ univ, hU.prod isOpen_univ⟩ with hW
  have hmem : ∀ z : W, (z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (finrank ℝ EM - 1)) ×
      EuclideanSpace ℝ (Fin (finrank ℝ EN - 1))) ∈ U ×ˢ (univ : Set (EuclideanSpace ℝ
        (Fin (finrank ℝ EM - 1)) × EuclideanSpace ℝ (Fin (finrank ℝ EN - 1)))) :=
    fun z => z.2
  refine ⟨W, ⟨U, hU⟩, fun z => φ z, fun z => ?_, hD,
    isSmoothOpenEmbedding_of_chart hc W rfl, fun z => hA z (hmem z), fun z => hB z (hmem z),
    fun _ => hp, fun _ => hq.trans rfl⟩
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

theorem exists_isotopy_cancel_pair_sheet
    (hdim : finrank ℝ EV = finrank ℝ EM + finrank ℝ EN) (h5 : 5 ≤ finrank ℝ EV)
    (h3 : 3 ≤ finrank ℝ EN)
    (hi : IsSmoothSheet EM EV i) (hic : IsClosed (range i))
    (hj : IsSmoothSheet EN EV j) (hjc : IsClosed (range j))
    (htr : IsTransverse EM EN 𝓘(ℝ, EV) i j)
    (hπ : finrank ℝ EM = 1 ∨ finrank ℝ EM = 2 →
      ∀ v : ↥(range j)ᶜ, Injective (FundamentalGroup.map (complementInclusion (range j)) v))
    (e : (EM × EN) ≃L[ℝ] EV) (oM : ManifoldOrientation EM M)
    (oN : NormalOrientation EN 𝓘(ℝ, EV) j)
    (hγ : IsEmbeddedArc EM γ) (hγ' : IsEmbeddedArc EN γ')
    (h01 : i (γ 0) = j (γ' 1)) (h10 : i (γ 1) = j (γ' 0))
    (hmiss : ∀ t ∈ Ioo (0 : ℝ) 1, i (γ t) ∉ range j)
    (hmiss' : ∀ t ∈ Ioo (0 : ℝ) 1, j (γ' t) ∉ range i)
    (hsign : intersectionSign e oM oN i (γ 0) (γ' 1) =
      -intersectionSign e oM oN i (γ 1) (γ' 0))
    (hnull : (arcLoop hi.isEmbedding.continuous hj.isEmbedding.continuous hγ.contMDiff.continuous
      hγ'.contMDiff.continuous h01 h10).Homotopic (Path.refl _)) :
    ∃ F : Isotopy V V,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V) ∧
      F.slice 0 = Homeomorph.refl V ∧
      IsCompact F.support ∧
      F.IsRel ((range i ∩ range j) \ {i (γ 0), i (γ 1)}) ∧
      F.slice 1 '' range i ∩ range j = (range i ∩ range j) \ {i (γ 0), i (γ 1)} := by
  obtain ⟨U, φ, ψ, hU, hD, hc, hA, hB, hp, hq⟩ := exists_model_chart hdim h5 h3 hi hic hj hjc htr
    hπ e oM oN hγ hγ' h01 h10 hmiss hmiss' hsign hnull
  exact exists_isotopy_of_model (U := U) hU hD (W := U ×ˢ univ)
    (fun z => ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩) hc.contMDiffOn hc.isOpen_image
    hc.contMDiffOn_inv hc.left_inv hA hB hp hq

theorem exists_isotopy_cancel_pair
    (hdim : finrank ℝ EV = finrank ℝ EM + finrank ℝ EN) (h5 : 5 ≤ finrank ℝ EV)
    (h3 : 3 ≤ finrank ℝ EN)
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ i) (hic : IsClosed (range i))
    (hj : Manifold.IsSmoothEmbedding 𝓘(ℝ, EN) 𝓘(ℝ, EV) ∞ j) (hjc : IsClosed (range j))
    (htr : IsTransverse EM EN 𝓘(ℝ, EV) i j)
    (hπ : finrank ℝ EM = 1 ∨ finrank ℝ EM = 2 →
      ∀ v : ↥(range j)ᶜ, Injective (FundamentalGroup.map (complementInclusion (range j)) v))
    (e : (EM × EN) ≃L[ℝ] EV) (oM : ManifoldOrientation EM M)
    (oN : NormalOrientation EN 𝓘(ℝ, EV) j)
    (hγ : IsEmbeddedArc EM γ) (hγ' : IsEmbeddedArc EN γ')
    (h01 : i (γ 0) = j (γ' 1)) (h10 : i (γ 1) = j (γ' 0))
    (hmiss : ∀ t ∈ Ioo (0 : ℝ) 1, i (γ t) ∉ range j)
    (hmiss' : ∀ t ∈ Ioo (0 : ℝ) 1, j (γ' t) ∉ range i)
    (hsign : intersectionSign e oM oN i (γ 0) (γ' 1) =
      -intersectionSign e oM oN i (γ 1) (γ' 0))
    (hnull : (arcLoop hi.isEmbedding.continuous hj.isEmbedding.continuous hγ.contMDiff.continuous
      hγ'.contMDiff.continuous h01 h10).Homotopic (Path.refl _)) :
    ∃ F : Isotopy V V,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V) ∧
      F.slice 0 = Homeomorph.refl V ∧
      IsCompact F.support ∧
      F.IsRel ((range i ∩ range j) \ {i (γ 0), i (γ 1)}) ∧
      F.slice 1 '' range i ∩ range j = (range i ∩ range j) \ {i (γ 0), i (γ 1)} :=
  exists_isotopy_cancel_pair_sheet hdim h5 h3 (isSmoothSheet_of_isSmoothEmbedding hi) hic
    (isSmoothSheet_of_isSmoothEmbedding hj) hjc htr hπ e oM oN hγ hγ' h01 h10 hmiss hmiss'
    hsign hnull

theorem exists_isOpen_inter_eq_singleton (hdim : finrank ℝ EV = finrank ℝ EM + finrank ℝ EN)
    (hi : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ i) (hj : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EV) ∞ j)
    {x : M} {y : N} (hxy : i x = j y)
    (htr : Surjective (crossingDerivative EM EN 𝓘(ℝ, EV) i j x y)) :
    ∃ O : Set (M × N), IsOpen O ∧ O ∩ {p : M × N | i p.1 = j p.2} = {(x, y)} := by
  have : Nonempty V := ⟨i x⟩
  obtain ⟨A⟩ := nonempty_ambient EV V
  set a := chartAt EM x with ha
  set b := chartAt EN y with hb
  set G : EM × EN → EuclideanSpace ℝ (Fin A.N) := fun w =>
    A.e (i (a.symm w.1)) - A.e (j (b.symm w.2)) with hG
  set w0 : EM × EN := (a x, b y) with hw0
  have has : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EM) ∞ a.symm (a x) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, EM)) (n := ∞) (x := x)).contMDiffAt
      (a.open_target.mem_nhds (mem_chart_target EM x))
  have hbs : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, EN) ∞ b.symm (b y) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, EN)) (n := ∞) (x := y)).contMDiffAt
      (b.open_target.mem_nhds (mem_chart_target EN y))
  have h1 : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ i ∘ a.symm) (a x) :=
    (A.contMDiff.comp hi).contMDiffAt.comp _ has
  have h2 : ContMDiffAt 𝓘(ℝ, EN) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ j ∘ b.symm) (b y) :=
    (A.contMDiff.comp hj).contMDiffAt.comp _ hbs
  have h1' : ContDiffAt ℝ ∞ (A.e ∘ i ∘ a.symm) (a x) := contMDiffAt_iff_contDiffAt.mp h1
  have h2' : ContDiffAt ℝ ∞ (A.e ∘ j ∘ b.symm) (b y) := contMDiffAt_iff_contDiffAt.mp h2
  have hGs : ContDiffAt ℝ ∞ G w0 :=
    (h1'.comp w0 contDiffAt_fst).sub (h2'.comp w0 contDiffAt_snd)
  have d1 : HasFDerivAt (fun w : EM × EN => A.e (i (a.symm w.1)))
      ((fderiv ℝ (A.e ∘ i ∘ a.symm) (a x)).comp (ContinuousLinearMap.fst ℝ EM EN)) w0 :=
    HasFDerivAt.comp w0 (g := A.e ∘ i ∘ a.symm) (f := Prod.fst)
      (h1'.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst
  have d2 : HasFDerivAt (fun w : EM × EN => A.e (j (b.symm w.2)))
      ((fderiv ℝ (A.e ∘ j ∘ b.symm) (b y)).comp (ContinuousLinearMap.snd ℝ EM EN)) w0 :=
    HasFDerivAt.comp w0 (g := A.e ∘ j ∘ b.symm) (f := Prod.snd)
      (h2'.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd
  have hGd : HasFDerivAt G ((fderiv ℝ (A.e ∘ i ∘ a.symm) (a x)).comp
      (ContinuousLinearMap.fst ℝ EM EN) - (fderiv ℝ (A.e ∘ j ∘ b.symm) (b y)).comp
      (ContinuousLinearMap.snd ℝ EM EN)) w0 := d1.sub d2
  have hax : a.symm (a x) = x := a.left_inv (mem_chart_source EM x)
  have hby : b.symm (b y) = y := b.left_inv (mem_chart_source EN y)
  have hinj : Injective ((fderiv ℝ (A.e ∘ i ∘ a.symm) (a x)).comp
      (ContinuousLinearMap.fst ℝ EM EN) - (fderiv ℝ (A.e ∘ j ∘ b.symm) (b y)).comp
      (ContinuousLinearMap.snd ℝ EM EN)) := by
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    set da : EM →L[ℝ] EM := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) a.symm (a x) with hda
    set db : EN →L[ℝ] EN := mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) b.symm (b y) with hdb
    set di : EM →L[ℝ] EV := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) i x with hdi
    set dj : EN →L[ℝ] EV := mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j y with hdj
    have e1 := fderiv_comp_chart_symm A hi x w.1
    have e2 := fderiv_comp_chart_symm A hj y w.2
    have h3 : fderiv ℝ (A.e ∘ i ∘ a.symm) (a x) w.1 =
        fderiv ℝ (A.e ∘ j ∘ b.symm) (b y) w.2 := sub_eq_zero.mp hw
    rw [e1, e2] at h3
    have hij : i x = j y := hxy
    have h4 : di (da w.1) = dj (db w.2) := by
      refine A.injective_mfderiv (i x) (h3.trans ?_)
      rw [hij]
      rfl
    have hsur := htr
    have hcr : Injective (crossingDerivative EM EN 𝓘(ℝ, EV) i j x y) := by
      have hd : finrank ℝ (EM × EN) = finrank ℝ EV := by
        rw [finrank_prod, hdim]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
        (f := (crossingDerivative EM EN 𝓘(ℝ, EV) i j x y : EM × EN →ₗ[ℝ] EV))).mpr hsur
    have h5 : crossingDerivative EM EN 𝓘(ℝ, EV) i j x y (da w.1, -(db w.2)) =
        crossingDerivative EM EN 𝓘(ℝ, EV) i j x y 0 := by
      rw [map_zero]
      change di (da w.1) + dj (-(db w.2)) = 0
      rw [map_neg, h4, add_neg_cancel]
    have h6 := hcr h5
    have h7 : da w.1 = 0 := congrArg Prod.fst h6
    have h8 : db w.2 = 0 := neg_eq_zero.mp (congrArg Prod.snd h6)
    exact Prod.ext (mfderiv_chart_symm_injective x (h7.trans (map_zero da).symm))
      (mfderiv_chart_symm_injective y (h8.trans (map_zero db).symm))
  obtain ⟨u, hu, hui⟩ := exists_injOn_nhds_of_injective_fderiv
    ((hGs.hasStrictFDerivAt' hGd (by simp))) hinj
  obtain ⟨u', hu'sub, hu'o, hw0u⟩ := _root_.mem_nhds_iff.mp hu
  set O : Set (M × N) := (a.source ×ˢ b.source) ∩ (fun p => (a p.1, b p.2)) ⁻¹' u' with hO
  have hOo : IsOpen O :=
    (a.continuousOn.prodMap b.continuousOn).isOpen_inter_preimage
      (a.open_source.prod b.open_source) hu'o
  refine ⟨O, hOo, ?_⟩
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨⟨⟨mem_chart_source EM x, mem_chart_source EN y⟩, hw0u⟩, hxy⟩)
  rintro ⟨m, n⟩ ⟨⟨⟨hm, hn⟩, hmu⟩, hmn⟩
  have hG0 : G w0 = 0 := by
    change A.e (i (a.symm (a x))) - A.e (j (b.symm (b y))) = 0
    rw [hax, hby, show i x = j y from hxy, sub_self]
  have hG1 : G (a m, b n) = 0 := by
    change A.e (i (a.symm (a m))) - A.e (j (b.symm (b n))) = 0
    rw [a.left_inv hm, b.left_inv hn, show i m = j n from hmn, sub_self]
  have h := hui (hu'sub hmu) (hu'sub hw0u) (hG1.trans hG0.symm)
  have h1m : m = x := a.injOn hm (mem_chart_source EM x) (congrArg Prod.fst h)
  have h1n : n = y := b.injOn hn (mem_chart_source EN y) (congrArg Prod.snd h)
  exact Prod.ext h1m h1n

theorem finite_intersections [CompactSpace M] [CompactSpace N]
    (hdim : finrank ℝ EV = finrank ℝ EM + finrank ℝ EN) (hi : IsSmoothSheet EM EV i)
    (hj : IsSmoothSheet EN EV j) (htr : IsTransverse EM EN 𝓘(ℝ, EV) i j) :
    {p : M × N | i p.1 = j p.2}.Finite := by
  have hc : IsCompact {p : M × N | i p.1 = j p.2} :=
    (isClosed_eq (hi.contMDiff.continuous.comp continuous_fst)
      (hj.contMDiff.continuous.comp continuous_snd)).isCompact
  refine hc.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)
  rintro ⟨x, y⟩ hxy
  exact exists_isOpen_inter_eq_singleton hdim hi.contMDiff hj.contMDiff hxy (htr x y hxy)

theorem exists_isotopy_single_point [CompactSpace M] [ConnectedSpace M] [CompactSpace N]
    [ConnectedSpace N] [SimplyConnectedSpace V]
    (hdim : finrank ℝ EV = finrank ℝ EM + finrank ℝ EN) (h2M : 2 ≤ finrank ℝ EM)
    (h3 : 3 ≤ finrank ℝ EN)
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ i)
    (hj : Manifold.IsSmoothEmbedding 𝓘(ℝ, EN) 𝓘(ℝ, EV) ∞ j)
    (htr : IsTransverse EM EN 𝓘(ℝ, EV) i j)
    (hπ : finrank ℝ EM = 2 → SimplyConnectedSpace ↥(range j)ᶜ)
    (e : (EM × EN) ≃L[ℝ] EV) (oM : ManifoldOrientation EM M) (oN : NormalOrientation EN 𝓘(ℝ, EV) j)
    (hnum : (∑ᶠ p : M × N, ∑ᶠ _ : i p.1 = j p.2, intersectionSign e oM oN i p.1 p.2) = 1 ∨
      (∑ᶠ p : M × N, ∑ᶠ _ : i p.1 = j p.2, intersectionSign e oM oN i p.1 p.2) = -1) :
    ∃ F : Isotopy V V,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V) (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V) ∧
      F.slice 0 = Homeomorph.refl V ∧
      IsCompact F.support ∧
      IsTransverse EM EN 𝓘(ℝ, EV) (F.slice 1 ∘ i) j ∧
      ∃! x, F.slice 1 (i x) ∈ range j := by
  classical
  have h5 : 5 ≤ finrank ℝ EV := by omega
  have : T2Space M := hi.isEmbedding.t2Space
  have : SecondCountableTopology M := hi.isEmbedding.secondCountableTopology
  have : T2Space N := hj.isEmbedding.t2Space
  have : SecondCountableTopology N := hj.isEmbedding.secondCountableTopology
  have hjs := isSmoothSheet_of_isSmoothEmbedding hj
  have hjc : IsClosed (range j) := (isCompact_range hjs.contMDiff.continuous).isClosed
  set sg : (M → V) → M × N → ℤ := fun i' p => intersectionSign e oM oN i' p.1 p.2 with hsg
  have key : ∀ (k : ℕ) (i' : M → V), IsSmoothSheet EM EV i' →
      IsTransverse EM EN 𝓘(ℝ, EV) i' j →
      ∀ hf : {p : M × N | i' p.1 = j p.2}.Finite, hf.toFinset.card = k →
      (∑ p ∈ hf.toFinset, sg i' p = 1 ∨ ∑ p ∈ hf.toFinset, sg i' p = -1) →
      ∃ F : Isotopy V V,
        F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V)
          (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V) ∧
        F.slice 0 = Homeomorph.refl V ∧ IsCompact F.support ∧
        IsTransverse EM EN 𝓘(ℝ, EV) (F.slice 1 ∘ i') j ∧ ∃! x, F.slice 1 (i' x) ∈ range j := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
    intro i' hi' htr' hf hk hsum
    set P := hf.toFinset with hP
    have hmemP : ∀ p, p ∈ P ↔ i' p.1 = j p.2 := fun p => hf.mem_toFinset
    have hinj' : Injective i' := hi'.isEmbedding.injective
    have hjinj : Injective j := hjs.isEmbedding.injective
    have huniq : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q := by
      intro p hp q hq h
      refine Prod.ext h (hjinj ?_)
      rw [← (hmemP p).mp hp, ← (hmemP q).mp hq, h]
    have huniq2 : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q := by
      intro p hp q hq h
      refine Prod.ext (hinj' ?_) h
      rw [(hmemP p).mp hp, (hmemP q).mp hq, h]
    have hunit : ∀ p ∈ P, sg i' p = 1 ∨ sg i' p = -1 := by
      intro p hp
      have hsur := htr' p.1 p.2 ((hmemP p).mp hp)
      have hd : finrank ℝ (EM × EN) = finrank ℝ EV := by
        rw [finrank_prod, hdim]
      have hcr : Injective (crossingDerivative EM EN 𝓘(ℝ, EV) i' j p.1 p.2) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
          (f := (crossingDerivative EM EN 𝓘(ℝ, EV) i' j p.1 p.2 : EM × EN →ₗ[ℝ] EV))).mpr hsur
      have hdet : LinearMap.det ((crossingDerivative EM EN 𝓘(ℝ, EV) i' j p.1 p.2 :
          EM × EN →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] EM × EN)) ≠ 0 :=
        (LinearEquiv.ofInjectiveEndo ((crossingDerivative EM EN 𝓘(ℝ, EV) i' j p.1 p.2 :
          EM × EN →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] EM × EN))
          (hcr.comp e.symm.injective)).isUnit_det'.ne_zero
      change (oM.sign p.1 : ℤ) * oN.sign p.2 * (SignType.sign _ : ℤ) = 1 ∨
        (oM.sign p.1 : ℤ) * oN.sign p.2 * (SignType.sign _ : ℤ) = -1
      rcases lt_or_gt_of_ne hdet with h3 | h3
      · rw [sign_neg h3]
        rcases Int.units_eq_one_or (oM.sign p.1) with h1 | h1 <;>
          rcases Int.units_eq_one_or (oN.sign p.2) with h2 | h2 <;>
          simp [h1, h2]
      · rw [sign_pos h3]
        rcases Int.units_eq_one_or (oM.sign p.1) with h1 | h1 <;>
          rcases Int.units_eq_one_or (oN.sign p.2) with h2 | h2 <;>
          simp [h1, h2]
    have hne : P.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h, Finset.sum_empty] at hsum
      omega
    by_cases h1 : P.card = 1
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      have hpP : p ∈ P := hp ▸ Finset.mem_singleton_self p
      set F : Isotopy V V := Isotopy.ofInverse (Φ := fun _ x => x) (Ψ := fun _ x => x)
        continuous_snd continuous_snd (fun _ _ => rfl) (fun _ _ => rfl) with hF
      have hFs : ∀ t x, F.slice t x = x := fun _ _ => rfl
      have hF1 : (F.slice 1 ∘ i' : M → V) = i' := rfl
      refine ⟨F, Isotopy.isSmooth_ofInverse (Φ := fun _ x => x) (Ψ := fun _ x => x)
        contMDiff_snd contMDiff_snd (fun _ _ => rfl) (fun _ _ => rfl), ?_, ?_, hF1 ▸ htr', ?_⟩
      · ext x
        rfl
      · have h : F.support = ∅ := by
          refine closure_empty_iff _ |>.mpr ?_
          refine eq_empty_of_forall_notMem fun x hx => ?_
          obtain ⟨t, ht⟩ := hx
          exact ht rfl
        rw [h]
        exact isCompact_empty
      refine ⟨p.1, ⟨p.2, ((hmemP p).mp hpP).symm⟩, fun x hx => ?_⟩
      obtain ⟨n, hn⟩ := hx
      have h2 : (x, n) ∈ P := (hmemP _).mpr hn.symm
      rw [hp, Finset.mem_singleton] at h2
      exact congrArg Prod.fst h2
    have h2 : 2 ≤ P.card := by
      have := hne.card_pos
      omega
    have hopp : ∃ p ∈ P, ∃ q ∈ P, sg i' p = -sg i' q := by
      by_contra h
      push Not at h
      obtain ⟨p0, hp0⟩ := hne
      have hall : ∀ q ∈ P, sg i' q = sg i' p0 := by
        intro q hq
        have h3 := h q hq p0 hp0
        rcases hunit q hq with h4 | h4 <;> rcases hunit p0 hp0 with h5 | h5 <;> omega
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul] at hsum
      have h6 : (2 : ℤ) ≤ (P.card : ℤ) := by
        exact_mod_cast h2
      rcases hunit p0 hp0 with h7 | h7 <;> rw [h7] at hsum <;> omega
    obtain ⟨p, hp, q, hq, hpq⟩ := hopp
    have hpq' : p ≠ q := by
      rintro rfl
      rcases hunit p hp with h | h <;> omega
    have hx12 : p.1 ≠ q.1 := fun h => hpq' (huniq p hp q hq h)
    have hy12 : p.2 ≠ q.2 := fun h => hpq' (huniq2 p hp q hq h)
    set SM : Set M := (Prod.fst '' (P : Set (M × N))) \ {p.1, q.1} with hSM
    set SN : Set N := (Prod.snd '' (P : Set (M × N))) \ {p.2, q.2} with hSN
    obtain ⟨γ, hγ, hγ0, hγ1, hγS⟩ := exists_embedded_arc (EM := EM) (M := M) h2M (S := SM)
      ((P.finite_toSet.image _).sdiff) (p := p.1) (q := q.1)
      (fun h => h.2 (Or.inl rfl)) (fun h => h.2 (Or.inr rfl)) hx12
    obtain ⟨γ', hγ', hγ'0, hγ'1, hγ'S⟩ := exists_embedded_arc (EM := EN) (M := N) (by omega)
      (S := SN) ((P.finite_toSet.image _).sdiff) (p := q.2) (q := p.2)
      (fun h => h.2 (Or.inr rfl)) (fun h => h.2 (Or.inl rfl)) hy12.symm
    have h01 : i' (γ 0) = j (γ' 1) := by
      rw [hγ0, hγ'1]
      exact (hmemP p).mp hp
    have h10 : i' (γ 1) = j (γ' 0) := by
      rw [hγ1, hγ'0]
      exact (hmemP q).mp hq
    have hmiss : ∀ t ∈ Ioo (0 : ℝ) 1, i' (γ t) ∉ range j := by
      rintro t ht ⟨n, hn⟩
      have h3 : (γ t, n) ∈ P := (hmemP _).mpr hn.symm
      have h4 : γ t = p.1 ∨ γ t = q.1 := by
        by_contra h
        exact hγS t ⟨⟨(γ t, n), h3, rfl⟩, h⟩
      rcases h4 with h4 | h4
      · rw [← hγ0] at h4
        exact ht.1.ne' (hγ.injOn (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ h4)
      · rw [← hγ1] at h4
        exact ht.2.ne (hγ.injOn (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ h4)
    have hmiss' : ∀ t ∈ Ioo (0 : ℝ) 1, j (γ' t) ∉ range i' := by
      rintro t ht ⟨m, hm⟩
      have h3 : (m, γ' t) ∈ P := (hmemP _).mpr hm
      have h4 : γ' t = p.2 ∨ γ' t = q.2 := by
        by_contra h
        exact hγ'S t ⟨⟨(m, γ' t), h3, rfl⟩, h⟩
      rcases h4 with h4 | h4
      · rw [← hγ'1] at h4
        exact ht.2.ne (hγ'.injOn (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ h4)
      · rw [← hγ'0] at h4
        exact ht.1.ne' (hγ'.injOn (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ h4)
    have hic' : IsClosed (range i') := (isCompact_range hi'.contMDiff.continuous).isClosed
    have hsign : intersectionSign e oM oN i' (γ 0) (γ' 1) =
        -intersectionSign e oM oN i' (γ 1) (γ' 0) := by
      rw [hγ0, hγ'1, hγ1, hγ'0]
      exact hpq
    obtain ⟨F, hFs, hF0, hFc, hFrel, hFim⟩ := exists_isotopy_cancel_pair_sheet hdim h5 h3 hi' hic'
      hjs hjc htr' (fun h v => by
        have : SimplyConnectedSpace ↥(range j)ᶜ := hπ (by omega)
        exact Function.injective_of_subsingleton _) e oM oN hγ hγ' h01 h10 hmiss hmiss' hsign
      (SimplyConnectedSpace.paths_homotopic _ _)
    have hA : i' (γ 0) = i' p.1 := congrArg i' hγ0
    have hB : i' (γ 1) = i' q.1 := congrArg i' hγ1
    rw [hA, hB] at hFrel hFim
    obtain ⟨U, hU, hSU, hfix⟩ := hFrel
    have hfixU : ∀ z ∈ U, F.slice 1 z = z := by
      intro z hz
      have h3 := hfix 1 hz
      rw [hF0] at h3
      exact h3
    set i2 : M → V := F.slice 1 ∘ i' with hi2
    have hF1s := F.contMDiff_slice (I := 𝓘(ℝ, EV)) hFs 1
    have hi2s : IsSmoothSheet EM EV i2 := by
      refine ⟨hF1s.1.comp hi'.contMDiff, (F.slice 1).isEmbedding.comp hi'.isEmbedding,
        fun x => ?_⟩
      have hF1d : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (F.slice 1) (i' x) :=
        hF1s.1.mdifferentiableAt (by simp)
      have hF1d' : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (F.slice 1).symm (F.slice 1 (i' x)) :=
        hF1s.2.mdifferentiableAt (by simp)
      have h3 := mfderiv_comp x (g := F.slice 1) (f := i') hF1d
        (hi'.contMDiff.mdifferentiableAt (by simp))
      have h4 := mfderiv_comp (i' x) (g := (F.slice 1).symm) (f := F.slice 1) hF1d' hF1d
      have h6 : ((F.slice 1).symm ∘ F.slice 1 : V → V) = id :=
        funext (F.slice 1).symm_apply_apply
      rw [h6, mfderiv_id] at h4
      intro a b hab
      have h7 := (DFunLike.congr_fun h3 a).symm.trans (hab.trans (DFunLike.congr_fun h3 b))
      refine hi'.injective_mfderiv x ?_
      exact (DFunLike.congr_fun h4 _).trans ((congrArg _ h7).trans (DFunLike.congr_fun h4 _).symm)
    have hmem2 : ∀ (x : M) (y : N), i2 x = j y →
        i' x = j y ∧ x ≠ p.1 ∧ x ≠ q.1 ∧ i2 =ᶠ[𝓝 x] i' := by
      intro x y h
      have h3 : j y ∈ F.slice 1 '' range i' ∩ range j :=
        ⟨⟨i' x, mem_range_self x, h⟩, mem_range_self y⟩
      rw [hFim] at h3
      have h4 : j y ∈ U := hSU h3
      have h5 : i' x = j y := (F.slice 1).injective (h.trans (hfixU _ h4).symm)
      refine ⟨h5, fun hx => h3.2 (Or.inl (by rw [← h5, hx])),
        fun hx => h3.2 (Or.inr (by rw [← h5, hx]; rfl)), ?_⟩
      have h6 : i' ⁻¹' U ∈ 𝓝 x :=
        hi'.contMDiff.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (h5 ▸ h4))
      filter_upwards [h6] with z hz
      exact hfixU _ hz
    have htr2 : IsTransverse EM EN 𝓘(ℝ, EV) i2 j := by
      intro x y h
      obtain ⟨h5, -, -, he⟩ := hmem2 x y h
      have h7 : crossingDerivative EM EN 𝓘(ℝ, EV) i2 j x y =
          crossingDerivative EM EN 𝓘(ℝ, EV) i' j x y := by
        unfold crossingDerivative
        rw [he.mfderiv_eq]
        rfl
      rw [h7]
      exact htr' x y h5
    have hf2 : {w : M × N | i2 w.1 = j w.2}.Finite :=
      finite_intersections hdim hi2s hjs htr2
    have hP2 : hf2.toFinset = (P.erase p).erase q := by
      ext w
      rw [hf2.mem_toFinset, Finset.mem_erase, Finset.mem_erase]
      constructor
      · intro h
        obtain ⟨h5, h6, h7, -⟩ := hmem2 w.1 w.2 h
        exact ⟨fun hw => h7 (congrArg Prod.fst hw), fun hw => h6 (congrArg Prod.fst hw),
          (hmemP w).mpr h5⟩
      · rintro ⟨h6, h7, h8⟩
        have h9 := (hmemP w).mp h8
        have h10 : j w.2 ∈ (range i' ∩ range j) \ {i' p.1, i' q.1} := by
          refine ⟨⟨⟨w.1, h9⟩, mem_range_self _⟩, ?_⟩
          rintro (h | h)
          · exact h7 (huniq w h8 p hp (hinj' (h9.trans h)))
          · exact h6 (huniq w h8 q hq (hinj' (h9.trans h)))
        have h11 : j w.2 ∈ U := hSU h10
        change F.slice 1 (i' w.1) = j w.2
        rw [h9, hfixU _ h11]
    have hsg2 : ∀ w ∈ (P.erase p).erase q, sg i2 w = sg i' w := by
      intro w hw
      rw [← hP2, hf2.mem_toFinset] at hw
      obtain ⟨-, -, -, he⟩ := hmem2 w.1 w.2 hw
      have h7 : crossingDerivative EM EN 𝓘(ℝ, EV) i2 j w.1 w.2 =
          crossingDerivative EM EN 𝓘(ℝ, EV) i' j w.1 w.2 := by
        unfold crossingDerivative
        rw [he.mfderiv_eq]
        rfl
      change intersectionSign e oM oN i2 w.1 w.2 = intersectionSign e oM oN i' w.1 w.2
      unfold intersectionSign
      rw [h7]
    have hqe : q ∈ P.erase p := Finset.mem_erase.mpr ⟨hpq'.symm, hq⟩
    have hsum2 : ∑ w ∈ hf2.toFinset, sg i2 w = ∑ w ∈ P, sg i' w := by
      rw [hP2, Finset.sum_congr rfl hsg2]
      have e1 := Finset.sum_erase_add P (sg i') hp
      have e2 := Finset.sum_erase_add (P.erase p) (sg i') hqe
      have e3 : sg i' p = -sg i' q := hpq
      linear_combination e2 + e1 - e3
    have hcard : hf2.toFinset.card < k := by
      rw [hP2, ← hk]
      exact (Finset.card_erase_le).trans_lt (Finset.card_erase_lt_of_mem hp)
    obtain ⟨G, hGs, hG0, hGc, hGtr, hGex⟩ := ih _ hcard i2 hi2s htr2 hf2 rfl (by
      rw [hsum2]
      exact hsum)
    have h11 : ∀ x, (F.comp G).slice 1 x = G.slice 1 (F.slice 1 x) := Isotopy.comp_slice F G 1
    obtain ⟨hc0, hcc⟩ := F.isCompact_support_comp G hF0 hG0 hFc hGc
    have h12 : ((F.comp G).slice 1 ∘ i' : M → V) = G.slice 1 ∘ i2 := funext fun x => h11 _
    refine ⟨F.comp G, F.isSmooth_comp G hFs hGs, hc0, hcc, h12 ▸ hGtr, ?_⟩
    have h13 : (fun x => (F.comp G).slice 1 (i' x) ∈ range j) =
        fun x => G.slice 1 (i2 x) ∈ range j := funext fun x => by
      rw [h11]
      rfl
    rw [h13]
    exact hGex
  have hfin := finite_intersections hdim (isSmoothSheet_of_isSmoothEmbedding hi) hjs htr
  have hsum : (∑ᶠ p : M × N, ∑ᶠ _ : i p.1 = j p.2, intersectionSign e oM oN i p.1 p.2) =
      ∑ p ∈ hfin.toFinset, sg i p := finsum_mem_eq_finite_toFinset_sum (sg i) hfin
  rw [hsum] at hnum
  exact key _ i (isSmoothSheet_of_isSmoothEmbedding hi) htr hfin rfl hnum

end Theorem66

section Kervaire

variable {V : Type*} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
  [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V] {q s α β : ℕ}

def intersectionElement
    (e : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))) ≃L[ℝ] EV)
    {f : HandleSphere (q + 3) → V} {t : HandleSphere (s + 4) → V}
    (oM : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)))
    (oN : NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) t)
    (hf : Continuous f) (ht : Continuous t) {v₀ : V} {m₀ : HandleSphere (q + 3)}
    {n₀ : HandleSphere (s + 4)} (δ : Path v₀ (f m₀)) (δ' : Path (t n₀) v₀) :
    MonoidAlgebra ℤ (FundamentalGroup V v₀) :=
  ∑ᶠ p : HandleSphere (q + 3) × HandleSphere (s + 4), ∑ᶠ h : f p.1 = t p.2,
    MonoidAlgebra.single (crossingElement hf ht δ δ' p.1 p.2 h)
      (intersectionSign e oM oN f p.1 p.2)

omit [FiniteDimensional ℝ EV] [T2Space V] [SecondCountableTopology V]
  [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem intersectionSign_eq_one_or (hdim : finrank ℝ EV = (q + 2) + (s + 3))
    {i : HandleSphere (q + 3) → V} {j : HandleSphere (s + 4) → V}
    (htr : IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
      𝓘(ℝ, EV) i j)
    (e : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))) ≃L[ℝ] EV)
    (oM : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)))
    (oN : NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) j)
    {x : HandleSphere (q + 3)} {y : HandleSphere (s + 4)} (h : i x = j y) :
    intersectionSign e oM oN i x y = 1 ∨ intersectionSign e oM oN i x y = -1 := by
  have : FiniteDimensional ℝ EV := e.toLinearEquiv.finiteDimensional
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))) =
      finrank ℝ EV := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hdim]
  set D : EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)) →ₗ[ℝ] EV :=
    ContinuousLinearMap.toLinearMap (show
      EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] EV from
        crossingDerivative (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
          𝓘(ℝ, EV) i j x y) with hD
  have hcr : Injective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := D)).mpr (htr x y h)
  have hdet : LinearMap.det (D ∘ₗ
      (e.symm : EV →ₗ[ℝ] EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3)))) ≠ 0 :=
    (LinearEquiv.ofInjectiveEndo (D ∘ₗ
      (e.symm : EV →ₗ[ℝ] EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))))
      (hcr.comp e.symm.injective)).isUnit_det'.ne_zero
  change (oM.sign x : ℤ) * oN.sign y * (SignType.sign (LinearMap.det (D ∘ₗ
      (e.symm : EV →ₗ[ℝ] EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))))) : ℤ)
      = 1 ∨
    (oM.sign x : ℤ) * oN.sign y * (SignType.sign (LinearMap.det (D ∘ₗ
      (e.symm : EV →ₗ[ℝ] EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))))) : ℤ)
      = -1
  rcases lt_or_gt_of_ne hdet with h3 | h3
  · rw [sign_neg h3]
    rcases Int.units_eq_one_or (oM.sign x) with h1 | h1 <;>
      rcases Int.units_eq_one_or (oN.sign y) with h2 | h2 <;> simp [h1, h2]
  · rw [sign_pos h3]
    rcases Int.units_eq_one_or (oM.sign x) with h1 | h1 <;>
      rcases Int.units_eq_one_or (oN.sign y) with h2 | h2 <;> simp [h1, h2]

omit [FiniteDimensional ℝ EV] [T2Space V] [SecondCountableTopology V]
  [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem coeff_intersectionElement_crossing
    (e : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))) ≃L[ℝ] EV)
    {i : HandleSphere (q + 3) → V} {j : HandleSphere (s + 4) → V}
    (oM : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)))
    (oN : NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) j)
    (hi : Continuous i) (hj : Continuous j) {v₀ : V} {m₀ : HandleSphere (q + 3)}
    {n₀ : HandleSphere (s + 4)} (δ : Path v₀ (i m₀)) (δ' : Path (j n₀) v₀)
    (hfin : {w : HandleSphere (q + 3) × HandleSphere (s + 4) | i w.1 = j w.2}.Finite)
    (hsign : ∀ x y, i x = j y →
      intersectionSign e oM oN i x y = 1 ∨ intersectionSign e oM oN i x y = -1)
    (hno : ∀ x y x' y' (h : i x = j y) (h' : i x' = j y'),
      crossingElement hi hj δ δ' x y h = crossingElement hi hj δ δ' x' y' h' →
      intersectionSign e oM oN i x y = -intersectionSign e oM oN i x' y' → False)
    {x₀ : HandleSphere (q + 3)} {y₀ : HandleSphere (s + 4)} (h₀ : i x₀ = j y₀) :
    ∃ n : ℕ, 0 < n ∧
      (intersectionElement e oM oN hi hj δ δ').coeff (crossingElement hi hj δ δ' x₀ y₀ h₀) =
        (n : ℤ) * intersectionSign e oM oN i x₀ y₀ ∧
      (n = 1 → ∀ x y (h : i x = j y),
        crossingElement hi hj δ δ' x y h = crossingElement hi hj δ δ' x₀ y₀ h₀ →
        x = x₀ ∧ y = y₀) := by
  classical
  set G : HandleSphere (q + 3) × HandleSphere (s + 4) →
      MonoidAlgebra ℤ (FundamentalGroup V v₀) := fun p =>
    if h : i p.1 = j p.2 then MonoidAlgebra.single (crossingElement hi hj δ δ' p.1 p.2 h)
      (intersectionSign e oM oN i p.1 p.2) else 0 with hG
  have hsum : intersectionElement e oM oN hi hj δ δ' = ∑ p ∈ hfin.toFinset, G p := by
    have h1 : intersectionElement e oM oN hi hj δ δ' = ∑ᶠ p, G p :=
      finsum_congr fun p => finsum_eq_dif _
    rw [h1]
    refine finsum_eq_sum_of_support_subset G fun p hp => ?_
    rw [hfin.coe_toFinset]
    by_contra h
    exact hp (dite_eq_right h)
  set S := hfin.toFinset.filter (fun p => ∃ h : i p.1 = j p.2,
    crossingElement hi hj δ δ' p.1 p.2 h = crossingElement hi hj δ δ' x₀ y₀ h₀) with hS
  have h0S : (x₀, y₀) ∈ S :=
    Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr h₀, h₀, rfl⟩
  refine ⟨S.card, Finset.card_pos.mpr ⟨_, h0S⟩, ?_, fun h1 x y h hg => ?_⟩
  · have h1 : ∀ p ∈ hfin.toFinset,
        (G p).coeff (crossingElement hi hj δ δ' x₀ y₀ h₀) =
          if (∃ h : i p.1 = j p.2,
            crossingElement hi hj δ δ' p.1 p.2 h = crossingElement hi hj δ δ' x₀ y₀ h₀)
          then intersectionSign e oM oN i x₀ y₀ else 0 := by
      intro p hp
      have h : i p.1 = j p.2 := hfin.mem_toFinset.mp hp
      have hGp : G p = MonoidAlgebra.single (crossingElement hi hj δ δ' p.1 p.2 h)
          (intersectionSign e oM oN i p.1 p.2) := dite_eq_left h
      rw [hGp, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hg : crossingElement hi hj δ δ' p.1 p.2 h = crossingElement hi hj δ δ' x₀ y₀ h₀
      · rw [ite_eq_left hg, ite_eq_left ⟨h, hg⟩]
        have h2 : ¬ intersectionSign e oM oN i p.1 p.2 = -intersectionSign e oM oN i x₀ y₀ :=
          fun hs => hno _ _ _ _ h h₀ hg hs
        rcases hsign _ _ h with h3 | h3 <;> rcases hsign _ _ h₀ with h4 | h4 <;> omega
      · rw [ite_eq_right hg, ite_eq_right fun ⟨_, hg'⟩ => hg hg']
    rw [hsum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_congr rfl h1,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have h2 : (x, y) ∈ S := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr h, h, hg⟩
    rw [ha, Finset.mem_singleton] at h0S h2
    exact Prod.ext_iff.mp (h2.trans h0S.symm)

theorem exists_isotopy_of_terminal
    (hdim : finrank ℝ EV = (q + 2) + (s + 3))
    {f : HandleSphere (q + 3) → V}
    (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EV) ∞ f)
    {t : Fin α → HandleSphere (s + 4) → V}
    (ht : ∀ k, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) ∞ (t k))
    (htd : Pairwise (Disjoint on fun k => range (t k)))
    (htr : ∀ k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
      (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) f (t k))
    (hπ : q = 0 → ∀ v : ↥(⋃ k, range (t k))ᶜ,
      Injective (FundamentalGroup.map (complementInclusion (⋃ k, range (t k))) v))
    {g : Fin β → HandleSphere (q + 3) → V}
    (hg : ∀ b, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EV) ∞ (g b))
    (hfg : ∀ b, Disjoint (range f) (range (g b)))
    (htrg : ∀ b k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
      (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) (g b) (t k))
    (e : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))) ≃L[ℝ] EV)
    (oM : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)))
    (oN : ∀ k, NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) (t k))
    {v₀ : V} {m₀ : HandleSphere (q + 3)} {n₀ : HandleSphere (s + 4)} (δ : Path v₀ (f m₀))
    (δ' : ∀ k, Path (t k n₀) v₀)
    (E : Fin α → MonoidAlgebra ℤ (FundamentalGroup V v₀))
    (hnum : ∀ k, intersectionElement e oM (oN k) hf.isEmbedding.continuous
      (ht k).isEmbedding.continuous δ (δ' k) = E k)
    (Q : (HandleSphere (q + 3) → V) → Prop)
    (hterm : ∀ (i' : HandleSphere (q + 3) → V)
      (hi' : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV i'),
      (∀ k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
        (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) i' (t k)) →
      ∀ (m : HandleSphere (q + 3)) (d : Path v₀ (i' m)),
      (∀ k, intersectionElement e oM (oN k) hi'.contMDiff.continuous
        (ht k).isEmbedding.continuous d (δ' k) = E k) →
      (∀ (x : HandleSphere (q + 3)) (y : HandleSphere (s + 4)) (k : Fin α)
        (x' : HandleSphere (q + 3)) (y' : HandleSphere (s + 4)) (h : i' x = t k y)
        (h' : i' x' = t k y'),
        crossingElement hi'.contMDiff.continuous (ht k).isEmbedding.continuous d (δ' k) x y h =
          crossingElement hi'.contMDiff.continuous (ht k).isEmbedding.continuous d (δ' k)
            x' y' h' →
        intersectionSign e oM (oN k) i' x y = -intersectionSign e oM (oN k) i' x' y' → False) →
      Q i') :
    ∃ F : Isotopy V V,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V) ∧
      F.slice 0 = Homeomorph.refl V ∧
      IsCompact F.support ∧
      F.IsRel (⋃ b, range (g b)) ∧
      (∀ k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
        𝓘(ℝ, EV) (F.slice 1 ∘ f) (t k)) ∧
      Q (F.slice 1 ∘ f) := by
  classical
  have : SimplyConnectedSpace (HandleSphere (q + 3)) := Slide.simplyConnectedSpace_sphere
    (by rw [finrank_euclideanSpace_fin]; omega)
  have : PathConnectedSpace (HandleSphere (s + 4)) := pathConnectedSpace_handleSphere (s + 2)
  have : SimplyConnectedSpace (HandleSphere (s + 4)) := Slide.simplyConnectedSpace_sphere
    (by rw [finrank_euclideanSpace_fin]; omega)
  set T := Sheets (HandleSphere (s + 4)) α with hT
  set j : T → V := fun z => t z.index z.point with hj
  have hEM : finrank ℝ (EuclideanSpace ℝ (Fin (q + 2))) = q + 2 := finrank_euclideanSpace_fin
  have hEN : finrank ℝ (EuclideanSpace ℝ (Fin (s + 3))) = s + 3 := finrank_euclideanSpace_fin
  have hdim' : finrank ℝ EV = finrank ℝ (EuclideanSpace ℝ (Fin (q + 2))) +
      finrank ℝ (EuclideanSpace ℝ (Fin (s + 3))) := by
    rw [hEM, hEN, hdim]
  have h4 : 4 < finrank ℝ EV := by omega
  have htsm : ∀ k, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) ∞ (t k) :=
    fun k => (ht k).contMDiff
  have hts : ∀ k, IsSmoothSheet (EuclideanSpace ℝ (Fin (s + 3))) EV (t k) := fun k =>
    isSmoothSheet_of_isSmoothEmbedding (ht k)
  have hgs : ∀ b, IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV (g b) := fun b =>
    isSmoothSheet_of_isSmoothEmbedding (hg b)
  have hjat : ∀ z : T, j =ᶠ[𝓝 z] t z.index ∘ Sheets.point := by
    intro z
    have h : ∀ᶠ w in 𝓝 z, w.index = z.index :=
      Sheets.continuous_index.continuousAt.preimage_mem_nhds
        ((isOpen_discrete {z.index}).mem_nhds rfl)
    filter_upwards [h] with w hw
    change t w.index w.point = t z.index w.point
    rw [hw]
  have hpt : ∀ z : T,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) (Sheets.point : T → (HandleSphere (s + 4))) z ∧
      (show EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (s + 3)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) (Sheets.point : T → (HandleSphere (s + 4))) z) =
        ContinuousLinearMap.id ℝ _ := by
    intro z
    refine mfderiv_eq_id_of_chart Sheets.continuous_point.continuousAt ?_
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin (s + 3))) z).open_target.mem_nhds
      (mem_chart_target (EuclideanSpace ℝ (Fin (s + 3))) z)] with w hw
    exact (chartAt (EuclideanSpace ℝ (Fin (s + 3))) z).right_inv hw
  have hjd : ∀ z : T, (show EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] EV from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) j z) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) (t z.index) z.point := by
    intro z
    have h := mfderiv_comp z (g := t z.index) (f := (Sheets.point : T → (HandleSphere (s + 4))))
      ((htsm z.index).mdifferentiableAt (by simp)) (hpt z).1
    rw [(hjat z).mfderiv_eq]
    refine ContinuousLinearMap.ext fun v => ?_
    exact (DFunLike.congr_fun h v).trans (congrArg _ (DFunLike.congr_fun (hpt z).2 v))
  have hjsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) ∞ j := by
    intro z
    exact (((htsm z.index).comp Sheets.contMDiff_point).contMDiffAt).congr_of_eventuallyEq (hjat z)
  have hjinj : Injective j := by
    intro a b h
    have hk : a.index = b.index := by
      by_contra hk
      exact Set.disjoint_left.mp (htd hk) (show j a ∈ range (t a.index) from ⟨a.point, rfl⟩)
        ⟨b.point, h.symm⟩
    have hp : a.point = b.point := by
      refine (hts b.index).isEmbedding.injective ?_
      rw [← hk]
      have h' : t a.index a.point = t b.index b.point := h
      rw [h', hk]
    exact Prod.ext hp hk
  have hjs : IsSmoothSheet (EuclideanSpace ℝ (Fin (s + 3))) EV j := by
    refine ⟨hjsm, (hjsm.continuous.isClosedEmbedding hjinj).isEmbedding, fun z a b hab => ?_⟩
    refine (hts z.index).injective_mfderiv z.point ?_
    exact (DFunLike.congr_fun (hjd z) a).symm.trans (hab.trans (DFunLike.congr_fun (hjd z) b))
  have htrj : ∀ i' : (HandleSphere (q + 3)) → V, (∀ k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
      (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) i' (t k)) →
      IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
        (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) i' j := by
    intro i' hi' x z h
    have h1 : crossingDerivative (EuclideanSpace ℝ (Fin (q + 2)))
        (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) i' j x z =
        crossingDerivative (EuclideanSpace ℝ (Fin (q + 2)))
          (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) i' (t z.index) x z.point := by
      exact congrArg (ContinuousLinearMap.coprod _) (hjd z)
    rw [h1]
    exact hi' z.index x z.point h
  set Z : Set V := ⋃ b, range (g b) with hZ
  have hZc : IsClosed Z := isClosed_iUnion_of_finite fun b =>
    (isCompact_range (hgs b).contMDiff.continuous).isClosed
  set V' : Opens V := ⟨Zᶜ, hZc.isOpen_compl⟩ with hV'
  set T' : Opens T := ⟨j ⁻¹' Zᶜ, hZc.isOpen_compl.preimage hjsm.continuous⟩ with hT'
  set Y : Set V := ⋃ k, range (t k) with hY
  have hYj : Y = range j := by
    ext v
    constructor
    · intro hv
      obtain ⟨k, y, hy⟩ := mem_iUnion.mp hv
      exact ⟨Sheets.mk y k, hy⟩
    · rintro ⟨z, hz⟩
      exact mem_iUnion.mpr ⟨z.index, z.point, hz⟩
  have hYc : IsClosed Y := hYj ▸ (isCompact_range hjsm.continuous).isClosed
  have hZF : Z = ⋃ b ∈ (Finset.univ : Finset (Fin β)), range (g b) := by
    rw [hZ]
    simp
  have hYF : Y = ⋃ k ∈ (Finset.univ : Finset (Fin α)), range (t k) := by
    rw [hY]
    simp
  have hgcl : ∀ b, IsClosed (range (g b)) := fun b =>
    (isCompact_range (hgs b).contMDiff.continuous).isClosed
  have htcl : ∀ k, IsClosed (range (t k)) := fun k =>
    (isCompact_range (hts k).contMDiff.continuous).isClosed
  have hcodg : 2 + finrank ℝ (EuclideanSpace ℝ (Fin (q + 2))) < finrank ℝ EV := by
    rw [hEM]
    omega
  have r1 : Reflect (Yᶜ \ Z) Yᶜ := by
    rw [hZF]
    exact reflect_diff_iUnion (fun b => (hgs b).contMDiff) hgcl h4 hcodg hYc.isOpen_compl _
  have r2 : Reflect Yᶜ (univ : Set V) := by
    by_cases hq : q = 0
    · refine reflect_of_injective fun v => ?_
      have key : ∀ (C : Set V), C = Y → ∀ v : ↥Cᶜ,
          Injective (FundamentalGroup.map (complementInclusion C) v) := by
        rintro C rfl v
        exact hπ hq v
      exact key _ (compl_compl Y) _
    · rw [compl_eq_univ_sdiff, hYF]
      refine reflect_diff_iUnion htsm htcl h4 ?_ isOpen_univ _
      rw [hEN]
      omega
  have rZ : Reflect Zᶜ (univ : Set V) := by
    rw [compl_eq_univ_sdiff, hZF]
    exact reflect_diff_iUnion (fun b => (hgs b).contMDiff) hgcl h4 hcodg isOpen_univ _
  have rW : Reflect (Yᶜ \ Z) Zᶜ :=
    Reflect.of_comp (fun v hv => hv.2) (subset_univ _) (r1.trans r2)
  set sg : ((HandleSphere (q + 3)) → V) → (HandleSphere (q + 3)) × T → ℤ := fun i' w =>
    intersectionSign e oM (oN w.2.index) i' w.1 w.2.point with hsg
  set gel : (i' : (HandleSphere (q + 3)) → V) → Continuous i' → ∀ (m : (HandleSphere (q + 3))), Path v₀ (i' m) → (HandleSphere (q + 3)) × T →
      FundamentalGroup V v₀ := fun i' hi' m d w =>
    if h : i' w.1 = t w.2.index w.2.point then
      crossingElement hi' (htsm w.2.index).continuous d (δ' w.2.index) w.1 w.2.point h else 1
    with hgel
  have elem : ∀ (i' : (HandleSphere (q + 3)) → V) (hi' : Continuous i') (m : (HandleSphere (q + 3))) (d : Path v₀ (i' m))
      (hf' : {w : (HandleSphere (q + 3)) × T | i' w.1 = j w.2}.Finite) (k : Fin α),
      intersectionElement e oM (oN k) hi' (htsm k).continuous d (δ' k) =
        ∑ w ∈ hf'.toFinset.filter (fun w => w.2.index = k),
          MonoidAlgebra.single (gel i' hi' m d w) (sg i' w) := by
    intro i' hi' m d hf' k
    set Pk := hf'.toFinset.filter (fun w => w.2.index = k) with hPk
    have hmem : ∀ w, w ∈ Pk ↔ i' w.1 = j w.2 ∧ w.2.index = k := by
      intro w
      rw [hPk, Finset.mem_filter, hf'.mem_toFinset]
      rfl
    set G : (HandleSphere (q + 3)) × (HandleSphere (s + 4)) → MonoidAlgebra ℤ (FundamentalGroup V v₀) := fun p =>
      if h : i' p.1 = t k p.2 then MonoidAlgebra.single
        (crossingElement hi' (htsm k).continuous d (δ' k) p.1 p.2 h)
        (intersectionSign e oM (oN k) i' p.1 p.2) else 0 with hG
    have h1 : intersectionElement e oM (oN k) hi' (htsm k).continuous d (δ' k) = ∑ᶠ p, G p := by
      refine finsum_congr fun p => ?_
      exact finsum_eq_dif _
    set proj : (HandleSphere (q + 3)) × T → (HandleSphere (q + 3)) × (HandleSphere (s + 4)) := fun w => (w.1, w.2.point) with hproj
    have hinj : InjOn proj Pk := by
      intro a ha b hb h
      have h2 := (hmem a).mp ha
      have h3 := (hmem b).mp hb
      refine Prod.ext (congrArg Prod.fst h :) (Prod.ext (congrArg Prod.snd h :) ?_)
      exact h2.2.trans h3.2.symm
    have h2 : support G ⊆ (Pk.image proj : Set ((HandleSphere (q + 3)) × (HandleSphere (s + 4)))) := by
      intro p hp
      have h3 : i' p.1 = t k p.2 := by
        by_contra h
        exact hp (dite_eq_right h)
      refine Finset.mem_image.mpr ⟨(p.1, Sheets.mk p.2 k), (hmem _).mpr ⟨h3, rfl⟩, rfl⟩
    rw [h1, finsum_eq_sum_of_support_subset G h2, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨h3, rfl⟩ := (hmem w).mp hw
    have h4 : i' w.1 = t w.2.index w.2.point := h3
    change G (w.1, w.2.point) = MonoidAlgebra.single (gel i' hi' m d w) (sg i' w)
    rw [hG, hgel]
    dsimp only
    rw [dite_eq_left h4, dite_eq_left h4]
  have key : ∀ (n : ℕ) (i' : (HandleSphere (q + 3)) → V) (hi's : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV i'),
      (∀ x, i' x ∉ Z) → (∀ k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
        (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) i' (t k)) → ∀ (m : (HandleSphere (q + 3))) (d : Path v₀ (i' m))
      (hf' : {w : (HandleSphere (q + 3)) × T | i' w.1 = j w.2}.Finite), hf'.toFinset.card = n →
      (∀ k, intersectionElement e oM (oN k) hi's.contMDiff.continuous (htsm k).continuous d
        (δ' k) = E k) →
      ∃ F : Isotopy V V,
        F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V)
          (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V) ∧
        F.slice 0 = Homeomorph.refl V ∧ IsCompact F.support ∧ F.IsRel Z ∧
        (∀ k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
          (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) (F.slice 1 ∘ i') (t k)) ∧
        Q (F.slice 1 ∘ i') := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
    intro i' hi's hZi htr' m d hf' hn hel
    have hi' : Continuous i' := hi's.contMDiff.continuous
    set P := hf'.toFinset with hP
    have hmemP : ∀ w, w ∈ P ↔ i' w.1 = j w.2 := fun w => hf'.mem_toFinset
    have hinj' : Injective i' := hi's.isEmbedding.injective
    have hel' : ∀ k, ∑ w ∈ P.filter (fun w => w.2.index = k),
        MonoidAlgebra.single (gel i' hi' m d w) (sg i' w) = E k := fun k =>
      (elem i' hi' m d hf' k).symm.trans (hel k)
    have hunit : ∀ w ∈ P, sg i' w = 1 ∨ sg i' w = -1 := fun w hw =>
      intersectionSign_eq_one_or hdim (htr' w.2.index) e oM (oN w.2.index)
        (((hmemP w).mp hw).trans (by rfl))
    by_cases hpair : ∃ p ∈ P, ∃ p' ∈ P, p.2.index = p'.2.index ∧
        gel i' hi' m d p = gel i' hi' m d p' ∧ sg i' p = -sg i' p'
    swap
    · set F : Isotopy V V := Isotopy.ofInverse (Φ := fun _ x => x) (Ψ := fun _ x => x)
        continuous_snd continuous_snd (fun _ _ => rfl) (fun _ _ => rfl) with hF
      have hsupp : F.support = ∅ := by
        refine closure_empty_iff _ |>.mpr (eq_empty_of_forall_notMem fun x hx => ?_)
        obtain ⟨t', ht'⟩ := hx
        exact ht' rfl
      refine ⟨F, Isotopy.isSmooth_ofInverse (Φ := fun _ x => x) (Ψ := fun _ x => x)
        contMDiff_snd contMDiff_snd (fun _ _ => rfl) (fun _ _ => rfl), ?_,
        hsupp ▸ isCompact_empty, ⟨univ, isOpen_univ, subset_univ _, fun _ _ _ => rfl⟩, htr', ?_⟩
      · ext x
        rfl
      change Q i'
      refine hterm i' hi's htr' m d hel fun x y k x' y' h h' hgg hss => hpair
        ⟨(x, Sheets.mk y k), (hmemP _).mpr h, (x', Sheets.mk y' k), (hmemP _).mpr h', rfl, ?_, hss⟩
      change (if h : i' x = t k y then _ else 1) = (if h : i' x' = t k y' then _ else 1)
      rw [dite_eq_left h, dite_eq_left h']
      exact hgg
    obtain ⟨⟨x1, z1⟩, hp, ⟨x2, z2⟩, hp', hkk, hgg, hss⟩ := hpair
    have hpp : ((x1, z1) : (HandleSphere (q + 3)) × T) ≠ (x2, z2) := by
      intro h
      rw [h] at hss
      rcases hunit _ hp' with h1 | h1 <;> omega
    have he1 : i' x1 = j z1 := (hmemP _).mp hp
    have he2 : i' x2 = j z2 := (hmemP _).mp hp'
    have hx12 : x1 ≠ x2 := by
      rintro rfl
      exact hpp (Prod.ext rfl (hjinj (he1.symm.trans he2)))
    obtain ⟨y1, k, rfl⟩ : ∃ (y : (HandleSphere (s + 4))) (k : Fin α), z1 = Sheets.mk y k :=
      ⟨z1.point, z1.index, rfl⟩
    obtain ⟨y2, k2, rfl⟩ : ∃ (y : (HandleSphere (s + 4))) (k : Fin α), z2 = Sheets.mk y k :=
      ⟨z2.point, z2.index, rfl⟩
    obtain rfl : k = k2 := hkk
    have he1' : i' x1 = t k y1 := he1
    have he2' : i' x2 = t k y2 := he2
    have hy12 : y1 ≠ y2 := by
      rintro rfl
      exact hx12 (hinj' (he1'.trans he2'.symm))
    set SM : Set (HandleSphere (q + 3)) := (Prod.fst '' (P : Set ((HandleSphere (q + 3)) × T))) \ {x1, x2} with hSM
    set SN : Set (HandleSphere (s + 4)) := ({y | ∃ x, (x, Sheets.mk y k) ∈ P} \ {y1, y2}) ∪ t k ⁻¹' Z with hSN
    have hZfin : (t k ⁻¹' Z).Finite := by
      have h1 : t k ⁻¹' Z = ⋃ b, Prod.snd '' {p : (HandleSphere (q + 3)) × (HandleSphere (s + 4)) | g b p.1 = t k p.2} := by
        ext y
        constructor
        · intro hy
          obtain ⟨b, x, hx⟩ := mem_iUnion.mp hy
          exact mem_iUnion.mpr ⟨b, (x, y), hx, rfl⟩
        · intro hy
          obtain ⟨b, ⟨x, y'⟩, hx, rfl⟩ := mem_iUnion.mp hy
          exact mem_iUnion.mpr ⟨b, x, hx⟩
      rw [h1]
      exact Set.finite_iUnion fun b =>
        (finite_intersections hdim' (hgs b) (hts k) (htrg b k)).image _
    have hSNfin : SN.Finite := by
      refine (Set.Finite.sdiff ?_).union hZfin
      refine ((P.finite_toSet.image fun w => w.2.point)).subset ?_
      rintro y ⟨x, hx⟩
      exact ⟨_, hx, rfl⟩
    have hy1Z : t k y1 ∉ Z := he1' ▸ hZi x1
    have hy2Z : t k y2 ∉ Z := he2' ▸ hZi x2
    obtain ⟨γ, hγ, hγ0, hγ1, hγS⟩ := exists_embedded_arc (EM := EuclideanSpace ℝ (Fin (q + 2)))
      (M := (HandleSphere (q + 3))) (by rw [hEM]; omega) (S := SM) ((P.finite_toSet.image _).sdiff) (p := x1) (q := x2)
      (fun h => h.2 (Or.inl rfl)) (fun h => h.2 (Or.inr rfl)) hx12
    obtain ⟨γ', hγ', hγ'0, hγ'1, hγ'S⟩ := exists_embedded_arc
      (EM := EuclideanSpace ℝ (Fin (s + 3))) (M := (HandleSphere (s + 4))) (by rw [hEN]; omega) (S := SN) hSNfin
      (p := y2) (q := y1)
      (by
        rintro (h | h)
        · exact h.2 (Or.inr rfl)
        · exact hy2Z h)
      (by
        rintro (h | h)
        · exact h.2 (Or.inl rfl)
        · exact hy1Z h) hy12.symm
    have hγ'T : ∀ a : ℝ, Sheets.mk (γ' a) k ∈ T' := fun a => by
      change t k (γ' a) ∈ Zᶜ
      exact fun h => hγ'S a (Or.inr h)
    set f' : (HandleSphere (q + 3)) → V' := fun x => ⟨i' x, hZi x⟩ with hf'd
    set j' : T' → V' := fun w => ⟨j w.1, w.2⟩ with hj'
    set γ'' : ℝ → T' := fun a => ⟨Sheets.mk (γ' a) k, hγ'T a⟩ with hγ''
    have valV : ∀ v : V', _ := fun v => mfderiv_subtype_val_id (E := EV) V' v
    have hf'sm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EV) ∞ f' := fun x =>
      (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 (hi's.contMDiff x)
    have hj'sm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) ∞ j' := fun w =>
      (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
        (hjsm.contMDiffAt.comp w contMDiff_subtype_val.contMDiffAt)
    have hf'd' : ∀ x, (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EV from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EV) f' x) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EV) i' x := by
      intro x
      have h := mfderiv_comp x (g := (Subtype.val : V' → V)) (f := f') (valV (f' x)).1
        (hf'sm.mdifferentiableAt (by simp))
      refine ContinuousLinearMap.ext fun v => ?_
      exact ((DFunLike.congr_fun h v).trans (DFunLike.congr_fun (valV (f' x)).2 _)).symm
    have hpv : ∀ w : T',
        MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) (fun w : T' => Sheets.point w.1) w ∧
        (show EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (s + 3)) from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
            𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) (fun w : T' => Sheets.point w.1) w) =
          ContinuousLinearMap.id ℝ _ := by
      intro w
      refine mfderiv_eq_id_of_chart
        (Sheets.continuous_point.comp continuous_subtype_val).continuousAt ?_
      filter_upwards [(chartAt (EuclideanSpace ℝ (Fin (s + 3))) w).open_target.mem_nhds
        (mem_chart_target (EuclideanSpace ℝ (Fin (s + 3))) w)] with a ha
      exact (chartAt (EuclideanSpace ℝ (Fin (s + 3))) w).right_inv ha
    have hj'd' : ∀ w : T', (show EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] EV from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) j' w) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) (t w.1.index) w.1.point := by
      intro w
      have h := mfderiv_comp w (g := (Subtype.val : V' → V)) (f := j') (valV (j' w)).1
        (hj'sm.mdifferentiableAt (by simp))
      have h' := mfderiv_comp w (g := j) (f := (Subtype.val : T' → T))
        (hjsm.mdifferentiableAt (by simp))
        (mfderiv_subtype_val_id (E := EuclideanSpace ℝ (Fin (s + 3))) T' w).1
      refine ContinuousLinearMap.ext fun v => ?_
      have h1 := (DFunLike.congr_fun h v).trans (DFunLike.congr_fun (valV (j' w)).2 _)
      have h2 := (DFunLike.congr_fun h' v).trans (congrArg (fun a => (show
        EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] EV from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) j w.1) a) (DFunLike.congr_fun
        (mfderiv_subtype_val_id (E := EuclideanSpace ℝ (Fin (s + 3))) T' w).2 v))
      exact (h1.symm.trans h2).trans (DFunLike.congr_fun (hjd w.1) v)
    have hcross : ∀ x (w : T'), crossingDerivative (EuclideanSpace ℝ (Fin (q + 2)))
        (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) f' j' x w =
        crossingDerivative (EuclideanSpace ℝ (Fin (q + 2)))
          (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) i' (t w.1.index) x w.1.point := by
      intro x w
      exact congrArg₂ ContinuousLinearMap.coprod (hf'd' x) (hj'd' w)
    have hf's : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f' := by
      refine ⟨hf'sm, hi's.isEmbedding.codRestrict Zᶜ hZi, fun x a b hab => ?_⟩
      refine hi's.injective_mfderiv x ?_
      exact (DFunLike.congr_fun (hf'd' x) a).symm.trans
        (hab.trans (DFunLike.congr_fun (hf'd' x) b))
    have hj'inj : Injective j' := fun a b h =>
      Subtype.ext (hjinj (congrArg Subtype.val h))
    have hj's : IsSmoothSheet (EuclideanSpace ℝ (Fin (s + 3))) EV j' := by
      refine ⟨hj'sm, ?_, fun w a b hab => ?_⟩
      · exact (hjs.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict Zᶜ fun w => w.2
      · refine (hts w.1.index).injective_mfderiv w.1.point ?_
        exact (DFunLike.congr_fun (hj'd' w) a).symm.trans
          (hab.trans (DFunLike.congr_fun (hj'd' w) b))
    have hf'c : IsClosed (range f') := (isCompact_range hf'sm.continuous).isClosed
    have hj'r : range j' = (Subtype.val : V' → V) ⁻¹' range j := by
      ext v
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨w.1, rfl⟩
      · rintro ⟨z, hz⟩
        have hzT : z ∈ T' := by
          change j z ∈ Zᶜ
          rw [hz]
          exact v.2
        exact ⟨⟨z, hzT⟩, Subtype.ext hz⟩
    have hj'c : IsClosed (range j') :=
      hj'r ▸ (isCompact_range hjsm.continuous).isClosed.preimage continuous_subtype_val
    have htr'' : IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
        (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) f' j' := by
      intro x w h
      rw [hcross]
      exact htr' w.1.index x w.1.point (congrArg Subtype.val h)
    have hπ' : finrank ℝ (EuclideanSpace ℝ (Fin (q + 2))) = 1 ∨
        finrank ℝ (EuclideanSpace ℝ (Fin (q + 2))) = 2 →
        ∀ v : ↥(range j')ᶜ, Injective (FundamentalGroup.map (complementInclusion (range j')) v) := by
      intro _ v
      refine (injective_iff_map_eq_one _).mpr fun a ha => ?_
      obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
      have haℓ : a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) := by
        rw [hℓ]
      rw [haℓ] at ha ⊢
      have hnull : (ℓ.map (complementInclusion (range j')).continuous).Homotopic
          (Path.refl (v : V')) := by
        refine Path.Homotopic.Quotient.exact ?_
        exact congrArg FundamentalGroup.toPath ha
      have hW : ∀ w : ↥(range j')ᶜ, w.1.1 ∈ Yᶜ \ Z := fun w =>
        ⟨fun h => w.2 ((Set.ext_iff.mp hj'r w.1).mpr ((Set.ext_iff.mp hYj w.1.1).mp h)), w.1.2⟩
      set toW : C(↥(range j')ᶜ, ↥(Yᶜ \ Z)) := ⟨fun w => ⟨w.1.1, hW w⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩ with htoW
      have hback : ∀ w : ↥(Yᶜ \ Z), (⟨w.1, w.2.2⟩ : V') ∈ (range j')ᶜ := fun w h =>
        w.2.1 ((Set.ext_iff.mp hYj w.1).mpr ((Set.ext_iff.mp hj'r _).mp h))
      set ofW : C(↥(Yᶜ \ Z), ↥(range j')ᶜ) := ⟨fun w => ⟨⟨w.1, w.2.2⟩, hback w⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩ with hofW
      obtain ⟨hsub, hR⟩ := rW
      have h1 : ((ℓ.map toW.continuous).map (continuous_inclusion hsub)).Homotopic
          (Path.refl (inclusion hsub (toW v))) :=
        hnull.map (⟨fun b => ⟨b.1, b.2⟩, continuous_subtype_val.subtype_mk _⟩ :
          C(V', ↥(Zᶜ : Set V)))
      have h2 := (hR _ _ h1).map ofW
      have h3 : ℓ.Homotopic (Path.refl v) := h2
      exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h3)
    set oN' : NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) j' :=
      { sign := fun w => (oN w.1.index).sign w.1.point
        compatible := by
          intro x
          set k0 := x.1.index with hk0
          set x0 := x.1.point with hx0
          have hpvc : Continuous fun w : T' => Sheets.point w.1 :=
            Sheets.continuous_point.comp continuous_subtype_val
          have h1 := hpvc.continuousAt.eventually ((oN k0).compatible x0)
          have h2 : ∀ᶠ w : T' in 𝓝 x, w.1.index = k0 :=
            (Sheets.continuous_index.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
              ((isOpen_discrete {k0}).mem_nhds rfl)
          have h3 : ∀ᶠ w : T' in 𝓝 x, Sheets.point w.1 ∈
              (chartAt (EuclideanSpace ℝ (Fin (s + 3))) x0).source :=
            hpvc.continuousAt.preimage_mem_nhds ((chartAt (EuclideanSpace ℝ (Fin (s + 3)))
              x0).open_source.mem_nhds (mem_chart_source _ x0))
          have h4 : ∀ᶠ w : T' in 𝓝 x, (j' w).1 ∈ (chartAt EV (j' x).1).source :=
            (continuous_subtype_val.comp hj'sm.continuous).continuousAt.preimage_mem_nhds
              ((chartAt EV (j' x).1).open_source.mem_nhds (mem_chart_source EV _))
          have h5 : ∀ᶠ w : T' in 𝓝 x,
              w ∈ (chartAt (EuclideanSpace ℝ (Fin (s + 3))) x).source :=
            (chartAt (EuclideanSpace ℝ (Fin (s + 3))) x).open_source.mem_nhds
              (mem_chart_source _ x)
          filter_upwards [h1, h2, h3, h4, h5] with w h1 h2 h3 h4 h5
          have e1 : (show EV →L[ℝ] EV from
              mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV (j' x)) (j' w)) =
              mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV (j' x).1) (j' w).1 :=
            mfderiv_chart_restrict (E := EV) (g := (Subtype.val : V' → V)) (y0 := (j' x).1)
              (valV (j' w)) h4 (ch := chartAt EV (j' x)) (Eventually.of_forall fun _ => rfl)
          have e2 : (show EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (s + 3)) from
              mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
                𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
                (chartAt (EuclideanSpace ℝ (Fin (s + 3))) x) w) =
              mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
                𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
                (chartAt (EuclideanSpace ℝ (Fin (s + 3))) x0) (Sheets.point w.1) :=
            mfderiv_chart_restrict (E := EuclideanSpace ℝ (Fin (s + 3)))
              (g := fun w : T' => Sheets.point w.1) (y0 := x0) (hpv w) h3
              (ch := chartAt (EuclideanSpace ℝ (Fin (s + 3))) x)
              (Eventually.of_forall fun _ => rfl)
          have e3 : (j' w).1 = t k0 (Sheets.point w.1) := by
            change t w.1.index w.1.point = t k0 w.1.point
            rw [h2]
          have e4 : (j' x).1 = t k0 x0 := rfl
          rw [e1, e2, e3, e4, h2]
          exact h1 } with hoN'
    have hsgn : ∀ x (w : T'), intersectionSign e oM oN' f' x w = sg i' (x, w.1) := by
      intro x w
      change (oM.sign x : ℤ) * (oN w.1.index).sign w.1.point * (SignType.sign _ : ℤ) =
        (oM.sign x : ℤ) * (oN w.1.index).sign w.1.point * (SignType.sign _ : ℤ)
      rw [hcross x w]
    have hγ'' : IsEmbeddedArc (EuclideanSpace ℝ (Fin (s + 3))) γ'' := by
      have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) ∞ γ'' := fun a =>
        (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
          (((Sheets.contMDiff_mk k).comp hγ'.contMDiff) a)
      refine ⟨hsm, fun a ha b hb h => ?_, fun a ha h => ?_⟩
      · exact hγ'.injOn ha hb (congrArg (fun w : T' => w.1.point) h)
      refine hγ'.mfderiv_ne a ha ?_
      have h1 := mfderiv_comp a (g := fun w : T' => Sheets.point w.1) (f := γ'') (hpv (γ'' a)).1
        (hsm.mdifferentiableAt (by simp))
      have h2 : ((fun w : T' => Sheets.point w.1) ∘ γ'') = γ' := rfl
      rw [h2] at h1
      refine h1.trans ?_
      rw [h]
      exact ContinuousLinearMap.comp_zero _
    have h01 : f' (γ 0) = j' (γ'' 1) := by
      refine Subtype.ext ?_
      change i' (γ 0) = t k (γ' 1)
      rw [hγ0, hγ'1]
      exact he1'
    have h10 : f' (γ 1) = j' (γ'' 0) := by
      refine Subtype.ext ?_
      change i' (γ 1) = t k (γ' 0)
      rw [hγ1, hγ'0]
      exact he2'
    have hmiss : ∀ a ∈ Ioo (0 : ℝ) 1, f' (γ a) ∉ range j' := by
      rintro a ha ⟨w, hw⟩
      have h3 : (γ a, w.1) ∈ P := (hmemP _).mpr (congrArg Subtype.val hw).symm
      have h4 : γ a = x1 ∨ γ a = x2 := by
        by_contra h
        exact hγS a ⟨⟨(γ a, w.1), h3, rfl⟩, h⟩
      rcases h4 with h4 | h4
      · rw [← hγ0] at h4
        exact ha.1.ne' (hγ.injOn (Ioo_subset_Icc_self ha) ⟨le_rfl, zero_le_one⟩ h4)
      · rw [← hγ1] at h4
        exact ha.2.ne (hγ.injOn (Ioo_subset_Icc_self ha) ⟨zero_le_one, le_rfl⟩ h4)
    have hmiss' : ∀ a ∈ Ioo (0 : ℝ) 1, j' (γ'' a) ∉ range f' := by
      rintro a ha ⟨x, hx⟩
      have h3 : (x, Sheets.mk (γ' a) k) ∈ P := (hmemP _).mpr (congrArg Subtype.val hx)
      have h4 : γ' a = y1 ∨ γ' a = y2 := by
        by_contra h
        exact hγ'S a (Or.inl ⟨⟨x, h3⟩, h⟩)
      rcases h4 with h4 | h4
      · rw [← hγ'1] at h4
        exact ha.2.ne (hγ'.injOn (Ioo_subset_Icc_self ha) ⟨zero_le_one, le_rfl⟩ h4)
      · rw [← hγ'0] at h4
        exact ha.1.ne' (hγ'.injOn (Ioo_subset_Icc_self ha) ⟨le_rfl, zero_le_one⟩ h4)
    have hsign : intersectionSign e oM oN' f' (γ 0) (γ'' 1) =
        -intersectionSign e oM oN' f' (γ 1) (γ'' 0) := by
      rw [hsgn, hsgn]
      change sg i' (γ 0, Sheets.mk (γ' 1) k) = -sg i' (γ 1, Sheets.mk (γ' 0) k)
      rw [hγ0, hγ'1, hγ1, hγ'0]
      exact hss
    have hnull : (arcLoop hf's.isEmbedding.continuous hj's.isEmbedding.continuous
        hγ.contMDiff.continuous hγ''.contMDiff.continuous h01 h10).Homotopic (Path.refl _) := by
      refine rZ.null _ ?_
      have hgg' : crossingElement hi' (htsm k).continuous d (δ' k) x1 y1 he1' =
          crossingElement hi' (htsm k).continuous d (δ' k) x2 y2 he2' := by
        have h1 := hgg
        change (if h : i' x1 = t k y1 then _ else 1) =
          (if h : i' x2 = t k y2 then _ else 1) at h1
        rwa [dite_eq_left he1', dite_eq_left he2'] at h1
      subst hγ0 hγ1 hγ'0 hγ'1
      have h := loop_null_of_crossingElement_eq hi' (htsm k).continuous d (δ' k) (γ 0) (γ 1)
        (γ' 1) (γ' 0) he1' he2' hgg' (arcPath γ hγ.contMDiff.continuous)
        (arcPath γ' hγ'.contMDiff.continuous)
      have h2 : (arcLoop hf's.isEmbedding.continuous hj's.isEmbedding.continuous
          hγ.contMDiff.continuous hγ''.contMDiff.continuous h01 h10).map
          continuous_subtype_val = ((arcPath γ hγ.contMDiff.continuous).map hi').trans
          (((arcPath γ' hγ'.contMDiff.continuous).map (htsm k).continuous).cast he2' he1') := by
        rw [arcLoop, Path.map_trans]
        rfl
      rw [h2]
      exact h
    obtain ⟨F', hF's, hF'0, hF'c, hF'rel, hF'im⟩ := exists_isotopy_cancel_pair_sheet
      (V := V') (M := (HandleSphere (q + 3))) (N := T') (i := f') (j := j') (γ := γ) (γ' := γ'') hdim' (by omega)
      (by rw [hEN]; omega) hf's hf'c hj's hj'c htr'' hπ' e oM oN' hγ hγ'' h01 h10 hmiss hmiss'
      hsign hnull
    have : Nonempty V' := ⟨f' x1⟩
    obtain ⟨F, hFs, hF0, hFc, hFZ, hFsl, hFout⟩ := exists_extend_isotopy (E := EV) V' F' hF's
      hF'0 hF'c
    have hFrelZ : F.IsRel Z := by
      refine ⟨F.supportᶜ, isClosed_closure.isOpen_compl, fun v hv h => hFZ h hv,
        fun a v hv => ?_⟩
      by_contra h
      exact hv (subset_closure ⟨a, h⟩)
    have hA : f' (γ 0) = f' x1 := congrArg f' hγ0
    have hB : f' (γ 1) = f' x2 := congrArg f' hγ1
    rw [hA, hB] at hF'rel hF'im
    obtain ⟨U, hU, hSU, hfix⟩ := hF'rel
    have hfixU : ∀ a, ∀ v ∈ U, F'.slice a v = v := by
      intro a v hv
      have h3 := hfix a hv
      rw [hF'0] at h3
      exact h3
    set i2 : (HandleSphere (q + 3)) → V := F.slice 1 ∘ i' with hi2
    have hi2f : ∀ x, i2 x = (F'.slice 1 (f' x)).1 := fun x => hFsl 1 (f' x)
    have hF1s := F.contMDiff_slice (I := 𝓘(ℝ, EV)) hFs 1
    have hi2s : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV i2 := by
      refine ⟨hF1s.1.comp hi's.contMDiff, (F.slice 1).isEmbedding.comp hi's.isEmbedding,
        fun x => ?_⟩
      have hF1d : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (F.slice 1) (i' x) :=
        hF1s.1.mdifferentiableAt (by simp)
      have hF1d' : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (F.slice 1).symm (F.slice 1 (i' x)) :=
        hF1s.2.mdifferentiableAt (by simp)
      have h3 := mfderiv_comp x (g := F.slice 1) (f := i') hF1d
        (hi's.contMDiff.mdifferentiableAt (by simp))
      have h4' := mfderiv_comp (i' x) (g := (F.slice 1).symm) (f := F.slice 1) hF1d' hF1d
      have h6 : ((F.slice 1).symm ∘ F.slice 1 : V → V) = id :=
        funext (F.slice 1).symm_apply_apply
      rw [h6, mfderiv_id] at h4'
      intro a b hab
      have h7 := (DFunLike.congr_fun h3 a).symm.trans (hab.trans (DFunLike.congr_fun h3 b))
      refine hi's.injective_mfderiv x ?_
      exact (DFunLike.congr_fun h4' _).trans ((congrArg _ h7).trans (DFunLike.congr_fun h4' _).symm)
    have hZi2 : ∀ x, i2 x ∉ Z := fun x => by
      rw [hi2f]
      exact (F'.slice 1 (f' x)).2
    have hmem2 : ∀ (x : (HandleSphere (q + 3))) (z : T), i2 x = j z →
        i' x = j z ∧ x ≠ x1 ∧ x ≠ x2 ∧ i2 =ᶠ[𝓝 x] i' ∧ ∀ a, F.slice a (i' x) = i' x := by
      intro x z h
      have hzT : z ∈ T' := by
        change j z ∈ Zᶜ
        rw [← h]
        exact hZi2 x
      set w : T' := ⟨z, hzT⟩ with hw
      have h1 : F'.slice 1 (f' x) = j' w := Subtype.ext ((hi2f x).symm.trans h)
      have h3 : j' w ∈ F'.slice 1 '' range f' ∩ range j' :=
        ⟨⟨f' x, mem_range_self x, h1⟩, mem_range_self w⟩
      rw [hF'im] at h3
      have h4' : j' w ∈ U := hSU h3
      have h5 : f' x = j' w := (F'.slice 1).injective (h1.trans (hfixU 1 _ h4').symm)
      have h5v : i' x = j z := congrArg Subtype.val h5
      have h8 : ∀ a, F.slice a (i' x) = i' x := by
        intro a
        have h9 : F'.slice a (f' x) = f' x := hfixU a _ (h5 ▸ h4')
        exact (hFsl a (f' x)).trans (congrArg Subtype.val h9)
      refine ⟨h5v, fun hx => h3.2 (Or.inl (by rw [← h5, hx])),
        fun hx => h3.2 (Or.inr (by rw [← h5, hx]; rfl)), ?_, h8⟩
      have h6 : f' ⁻¹' U ∈ 𝓝 x :=
        hf'sm.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (h5 ▸ h4'))
      filter_upwards [h6] with a ha
      rw [hi2f]
      exact congrArg Subtype.val (hfixU 1 _ ha)
    have htr2 : ∀ k', IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
        (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) i2 (t k') := by
      intro k' x y h
      obtain ⟨h5, -, -, he, -⟩ := hmem2 x (Sheets.mk y k') h
      have h7 : crossingDerivative (EuclideanSpace ℝ (Fin (q + 2)))
          (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) i2 (t k') x y =
          crossingDerivative (EuclideanSpace ℝ (Fin (q + 2)))
            (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) i' (t k') x y := by
        unfold crossingDerivative
        rw [he.mfderiv_eq]
        rfl
      rw [h7]
      exact htr' k' x y h5
    have hf2 : {w : (HandleSphere (q + 3)) × T | i2 w.1 = j w.2}.Finite :=
      finite_intersections hdim' hi2s hjs (htrj i2 htr2)
    set p1 : (HandleSphere (q + 3)) × T := (x1, Sheets.mk y1 k) with hp1
    set p2 : (HandleSphere (q + 3)) × T := (x2, Sheets.mk y2 k) with hp2
    have hP2 : hf2.toFinset = (P.erase p1).erase p2 := by
      ext w
      rw [hf2.mem_toFinset, Finset.mem_erase, Finset.mem_erase]
      constructor
      · intro h
        obtain ⟨h5, h6, h7, -⟩ := hmem2 w.1 w.2 h
        exact ⟨fun hw => h7 (congrArg Prod.fst hw), fun hw => h6 (congrArg Prod.fst hw),
          (hmemP w).mpr h5⟩
      · rintro ⟨h6, h7, h8⟩
        have h9 := (hmemP w).mp h8
        have hzT : w.2 ∈ T' := by
          change j w.2 ∈ Zᶜ
          rw [← h9]
          exact hZi _
        set w' : T' := ⟨w.2, hzT⟩ with hw'
        have h10 : j' w' ∈ (range f' ∩ range j') \ {f' x1, f' x2} := by
          refine ⟨⟨⟨w.1, Subtype.ext h9⟩, mem_range_self _⟩, ?_⟩
          rintro (h | h)
          · have h11 : i' w.1 = i' x1 := h9.trans (congrArg Subtype.val h)
            have h12 := hinj' h11
            refine h7 (Prod.ext h12 (hjinj ?_))
            rw [← h9, h12]
            exact he1
          · have h11 : i' w.1 = i' x2 := h9.trans (congrArg Subtype.val h)
            have h12 := hinj' h11
            refine h6 (Prod.ext h12 (hjinj ?_))
            rw [← h9, h12]
            exact he2
        have h11 : j' w' ∈ U := hSU h10
        have h12 : f' w.1 = j' w' := Subtype.ext h9
        change i2 w.1 = j w.2
        rw [hi2f, h12, hfixU 1 _ h11]
    set track : Path (i' m) (i2 m) :=
      { toFun := fun a => F.slice a (i' m)
        continuous_toFun := (continuous_snd.comp F.toHomeomorph.continuous).comp
          (continuous_id.prodMk continuous_const)
        source' := by
          rw [hF0]
          rfl
        target' := rfl } with htrack
    set d2 : Path v₀ (i2 m) := d.trans track with hd2
    set H : ContinuousMap.Homotopy ⟨i', hi'⟩ ⟨i2, hi2s.contMDiff.continuous⟩ :=
      { toFun := fun a => F.slice a.1 (i' a.2)
        continuous_toFun := (continuous_snd.comp F.toHomeomorph.continuous).comp
          (continuous_fst.prodMk (hi'.comp continuous_snd))
        map_zero_left := fun x => by
          change F.slice 0 (i' x) = i' x
          rw [hF0]
          rfl
        map_one_left := fun _ => rfl } with hH
    have hw2 : ∀ w ∈ (P.erase p1).erase p2,
        gel i2 hi2s.contMDiff.continuous m d2 w = gel i' hi' m d w ∧ sg i2 w = sg i' w := by
      intro w hw
      rw [← hP2, hf2.mem_toFinset] at hw
      obtain ⟨h5, -, -, he, hfa⟩ := hmem2 w.1 w.2 hw
      constructor
      · have h5' : i' w.1 = t w.2.index w.2.point := h5
        have hw' : i2 w.1 = t w.2.index w.2.point := hw
        change (if h : i2 w.1 = t w.2.index w.2.point then _ else 1) =
          (if h : i' w.1 = t w.2.index w.2.point then _ else 1)
        rw [dite_eq_left hw', dite_eq_left h5']
        have h := crossingElement_of_homotopy hi' hi2s.contMDiff.continuous
          (htsm w.2.index).continuous d (δ' w.2.index) H w.1 w.2.point h5' hw' (fun a => hfa a)
        have h6 : H.evalAt m = track := by
          ext a
          rfl
        rw [h6] at h
        exact h
      · have h7 : crossingDerivative (EuclideanSpace ℝ (Fin (q + 2)))
            (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) i2 (t w.2.index) w.1 w.2.point =
            crossingDerivative (EuclideanSpace ℝ (Fin (q + 2)))
              (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) i' (t w.2.index) w.1 w.2.point := by
          unfold crossingDerivative
          rw [he.mfderiv_eq]
          rfl
        change intersectionSign e oM (oN w.2.index) i2 w.1 w.2.point =
          intersectionSign e oM (oN w.2.index) i' w.1 w.2.point
        unfold intersectionSign
        rw [h7]
    have hp2e : p2 ∈ P.erase p1 := Finset.mem_erase.mpr ⟨hpp.symm, hp'⟩
    have hel2 : ∀ k', intersectionElement e oM (oN k') hi2s.contMDiff.continuous
        (htsm k').continuous d2 (δ' k') = E k' := by
      intro k'
      rw [elem i2 hi2s.contMDiff.continuous m d2 hf2 k', ← hel' k', hP2]
      have h1 : ∑ w ∈ ((P.erase p1).erase p2).filter (fun w => w.2.index = k'),
          MonoidAlgebra.single (gel i2 hi2s.contMDiff.continuous m d2 w) (sg i2 w) =
          ∑ w ∈ ((P.erase p1).erase p2).filter (fun w => w.2.index = k'),
            MonoidAlgebra.single (gel i' hi' m d w) (sg i' w) :=
        Finset.sum_congr rfl fun w hw => by
          obtain ⟨a, b⟩ := hw2 w (Finset.mem_filter.mp hw).1
          rw [a, b]
      rw [h1, Finset.sum_filter, Finset.sum_filter]
      set F0 : (HandleSphere (q + 3)) × T → MonoidAlgebra ℤ (FundamentalGroup V v₀) := fun w =>
        if w.2.index = k' then MonoidAlgebra.single (gel i' hi' m d w) (sg i' w) else 0 with hF0'
      have e1 := Finset.sum_erase_add P F0 hp
      have e2 := Finset.sum_erase_add (P.erase p1) F0 hp2e
      have e3 : F0 p1 + F0 p2 = 0 := by
        change (if k = k' then MonoidAlgebra.single (gel i' hi' m d p1) (sg i' p1) else 0) +
          (if k = k' then MonoidAlgebra.single (gel i' hi' m d p2) (sg i' p2) else 0) = 0
        split_ifs
        · rw [hgg, hss, MonoidAlgebra.single_neg, neg_add_cancel]
        · rw [add_zero]
      change ∑ w ∈ (P.erase p1).erase p2, F0 w = ∑ w ∈ P, F0 w
      rw [← e1, ← e2, add_assoc, add_comm (F0 p2), e3, add_zero]
    have hcard : hf2.toFinset.card < n := by
      rw [hP2, ← hn]
      exact (Finset.card_erase_le).trans_lt (Finset.card_erase_lt_of_mem hp)
    obtain ⟨G, hGs, hG0, hGc, hGrel, hGtr, hGQ⟩ := ih _ hcard i2 hi2s hZi2 htr2 m d2 hf2
      rfl hel2
    have h11 : ∀ x, (F.comp G).slice 1 x = G.slice 1 (F.slice 1 x) := Isotopy.comp_slice F G 1
    obtain ⟨hc0, hcc⟩ := F.isCompact_support_comp G hF0 hG0 hFc hGc
    have h12 : ((F.comp G).slice 1 ∘ i' : (HandleSphere (q + 3)) → V) = G.slice 1 ∘ i2 := funext fun x => h11 _
    have hrel : (F.comp G).IsRel Z := by
      obtain ⟨U1, hU1, hZ1, h1⟩ := hFrelZ
      obtain ⟨U2, hU2, hZ2, h2⟩ := hGrel
      refine ⟨U1 ∩ U2, hU1.inter hU2, subset_inter hZ1 hZ2, fun a v hv => ?_⟩
      have e1 : F.slice a v = v := by
        have h := h1 a hv.1
        rw [hF0] at h
        exact h
      have e2 : G.slice a v = v := by
        have h := h2 a hv.2
        rw [hG0] at h
        exact h
      rw [hc0, Isotopy.comp_slice, e1, e2]
      rfl
    exact ⟨F.comp G, F.isSmooth_comp G hFs hGs, hc0, hcc, hrel, h12 ▸ hGtr, h12 ▸ hGQ⟩
  have hfs : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f :=
    isSmoothSheet_of_isSmoothEmbedding hf
  have hfZ : ∀ x, f x ∉ Z := fun x h => by
    obtain ⟨b, hb⟩ := mem_iUnion.mp h
    exact (hfg b).le_bot (show f x ∈ range f ∩ range (g b) from ⟨mem_range_self x, hb⟩)
  have hfin := finite_intersections hdim' hfs hjs (htrj f htr)
  exact key _ f hfs hfZ htr m₀ δ hfin rfl hnum

theorem exists_isotopy_of_intersectionElement
    (hdim : finrank ℝ EV = (q + 2) + (s + 3))
    {f : HandleSphere (q + 3) → V}
    (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EV) ∞ f)
    {t : Fin α → HandleSphere (s + 4) → V}
    (ht : ∀ k, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) ∞ (t k))
    (htd : Pairwise (Disjoint on fun k => range (t k)))
    (htr : ∀ k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
      (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) f (t k))
    (hπ : q = 0 → ∀ v : ↥(⋃ k, range (t k))ᶜ,
      Injective (FundamentalGroup.map (complementInclusion (⋃ k, range (t k))) v))
    {g : Fin β → HandleSphere (q + 3) → V}
    (hg : ∀ b, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EV) ∞ (g b))
    (hfg : ∀ b, Disjoint (range f) (range (g b)))
    (htrg : ∀ b k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
      (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) (g b) (t k))
    (e : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))) ≃L[ℝ] EV)
    (oM : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)))
    (oN : ∀ k, NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) (t k))
    {v₀ : V} {m₀ : HandleSphere (q + 3)} {n₀ : HandleSphere (s + 4)} (δ : Path v₀ (f m₀))
    (δ' : ∀ k, Path (t k n₀) v₀) (k₀ : Fin α) (c : FundamentalGroup V v₀) (u : ℤˣ)
    (hnum : ∀ k, intersectionElement e oM (oN k) hf.isEmbedding.continuous
      (ht k).isEmbedding.continuous δ (δ' k) =
        if k = k₀ then MonoidAlgebra.single c (u : ℤ) else 0) :
    ∃ F : Isotopy V V,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V) ∧
      F.slice 0 = Homeomorph.refl V ∧
      IsCompact F.support ∧
      F.IsRel (⋃ b, range (g b)) ∧
      (∀ k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
        𝓘(ℝ, EV) (F.slice 1 ∘ f) (t k)) ∧
      (∃! x, F.slice 1 (f x) ∈ range (t k₀)) ∧
      ∀ k, k ≠ k₀ → Disjoint (range (F.slice 1 ∘ f)) (range (t k)) := by
  classical
  refine exists_isotopy_of_terminal hdim hf ht htd htr hπ hg hfg htrg e oM oN δ δ'
    (fun k => if k = k₀ then MonoidAlgebra.single c (u : ℤ) else 0) hnum
    (fun i' => (∃! x, i' x ∈ range (t k₀)) ∧ ∀ k, k ≠ k₀ → Disjoint (range i') (range (t k)))
    fun i' hi' htr' m d hel hno => ?_
  have hts : ∀ k, IsSmoothSheet (EuclideanSpace ℝ (Fin (s + 3))) EV (t k) := fun k =>
    isSmoothSheet_of_isSmoothEmbedding (ht k)
  have hsign : ∀ (k : Fin α) (x : HandleSphere (q + 3)) (y : HandleSphere (s + 4)),
      i' x = t k y → intersectionSign e oM (oN k) i' x y = 1 ∨
        intersectionSign e oM (oN k) i' x y = -1 := fun k x y h =>
    intersectionSign_eq_one_or hdim (htr' k) e oM (oN k) h
  have key : ∀ (k : Fin α) (x : HandleSphere (q + 3)) (y : HandleSphere (s + 4))
      (h : i' x = t k y), ∃ n : ℕ, 0 < n ∧
      (if k = k₀ then MonoidAlgebra.single c (u : ℤ) else 0).coeff
        (crossingElement hi'.contMDiff.continuous (ht k).isEmbedding.continuous d (δ' k) x y h) =
        (n : ℤ) * intersectionSign e oM (oN k) i' x y ∧
      (n = 1 → ∀ x' y' (h' : i' x' = t k y'),
        crossingElement hi'.contMDiff.continuous (ht k).isEmbedding.continuous d (δ' k) x' y' h' =
          crossingElement hi'.contMDiff.continuous (ht k).isEmbedding.continuous d (δ' k) x y h →
        x' = x ∧ y' = y) := by
    intro k x y h
    rw [← hel k]
    exact coeff_intersectionElement_crossing e oM (oN k) _ _ d (δ' k)
      (finite_intersections (by
        rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hdim]) hi' (hts k) (htr' k))
      (hsign k) (fun x y x' y' h h' => hno x y k x' y' h h') h
  constructor
  · obtain ⟨x0, y0, h0⟩ : ∃ (x : HandleSphere (q + 3)) (y : HandleSphere (s + 4)),
        i' x = t k₀ y := by
      by_contra hne
      have h1 := hel k₀
      rw [ite_eq_left rfl, intersectionElement, finsum_eq_zero_of_forall_eq_zero fun p => by
        have : IsEmpty (i' p.1 = t k₀ p.2) := ⟨fun h => hne ⟨p.1, p.2, h⟩⟩
        exact finsum_of_isEmpty _] at h1
      have h2 := congrArg (fun a => a.coeff c) h1
      simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_same] at h2
      exact u.ne_zero h2.symm
    have hval : ∀ x y (h : i' x = t k₀ y),
        crossingElement hi'.contMDiff.continuous (ht k₀).isEmbedding.continuous d (δ' k₀)
          x y h = c ∧
        ∀ x' y' (h' : i' x' = t k₀ y'),
          crossingElement hi'.contMDiff.continuous (ht k₀).isEmbedding.continuous d (δ' k₀)
            x' y' h' = c → x' = x ∧ y' = y := by
      intro x y h
      obtain ⟨n, hn, hcoef, huniq⟩ := key k₀ x y h
      rw [ite_eq_left rfl, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hcoef
      have hs := hsign k₀ x y h
      split_ifs at hcoef with hc
      swap
      · rcases hs with h | h <;> rw [h] at hcoef <;> omega
      have hn1 : n = 1 := by
        rcases Int.units_eq_one_or u with h3 | h3 <;> rcases hs with h | h <;>
          rw [h, h3] at hcoef <;> simp only [Units.val_one, Units.val_neg] at hcoef <;> omega
      exact ⟨hc.symm, fun x' y' h' hg => huniq hn1 x' y' h' (hg.trans hc)⟩
    refine ⟨x0, ⟨y0, h0.symm⟩, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hx
    exact ((hval x0 y0 h0).2 x y hy.symm (hval x y hy.symm).1).1
  · intro k hk
    rw [Set.disjoint_left]
    rintro v ⟨x, rfl⟩ ⟨y, hy⟩
    obtain ⟨n, hn, hcoef, -⟩ := key k x y hy.symm
    rw [ite_eq_right hk, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoef
    rcases hsign k x y hy.symm with h | h <;> rw [h] at hcoef <;> omega

theorem exists_isotopy_disjoint_of_intersectionElement_eq_zero
    (hdim : finrank ℝ EV = (q + 2) + (s + 3))
    {f : HandleSphere (q + 3) → V}
    (hf : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EV) ∞ f)
    {t : Fin α → HandleSphere (s + 4) → V}
    (ht : ∀ k, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) ∞ (t k))
    (htd : Pairwise (Disjoint on fun k => range (t k)))
    (htr : ∀ k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
      (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) f (t k))
    (hπ : q = 0 → ∀ v : ↥(⋃ k, range (t k))ᶜ,
      Injective (FundamentalGroup.map (complementInclusion (⋃ k, range (t k))) v))
    {g : Fin β → HandleSphere (q + 3) → V}
    (hg : ∀ b, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EV) ∞ (g b))
    (hfg : ∀ b, Disjoint (range f) (range (g b)))
    (htrg : ∀ b k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
      (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) (g b) (t k))
    (e : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (s + 3))) ≃L[ℝ] EV)
    (oM : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)))
    (oN : ∀ k, NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, EV) (t k))
    {v₀ : V} {m₀ : HandleSphere (q + 3)} {n₀ : HandleSphere (s + 4)} (δ : Path v₀ (f m₀))
    (δ' : ∀ k, Path (t k n₀) v₀)
    (hnum : ∀ k, intersectionElement e oM (oN k) hf.isEmbedding.continuous
      (ht k).isEmbedding.continuous δ (δ' k) = 0) :
    ∃ F : Isotopy V V,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V) ∧
      F.slice 0 = Homeomorph.refl V ∧
      IsCompact F.support ∧
      F.IsRel (⋃ b, range (g b)) ∧
      (∀ k, IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
        𝓘(ℝ, EV) (F.slice 1 ∘ f) (t k)) ∧
      ∀ k, Disjoint (range (F.slice 1 ∘ f)) (range (t k)) := by
  classical
  refine exists_isotopy_of_terminal hdim hf ht htd htr hπ hg hfg htrg e oM oN δ δ'
    (fun _ => 0) hnum (fun i' => ∀ k, Disjoint (range i') (range (t k)))
    fun i' hi' htr' m d hel hno k => ?_
  rw [Set.disjoint_left]
  rintro v ⟨x, rfl⟩ ⟨y, hy⟩
  have hsign : ∀ x y, i' x = t k y → intersectionSign e oM (oN k) i' x y = 1 ∨
      intersectionSign e oM (oN k) i' x y = -1 := fun x y h =>
    intersectionSign_eq_one_or hdim (htr' k) e oM (oN k) h
  obtain ⟨n, hn, hcoef, -⟩ := coeff_intersectionElement_crossing e oM (oN k)
    hi'.contMDiff.continuous (ht k).isEmbedding.continuous d (δ' k)
    (finite_intersections (by
      rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hdim]) hi'
      (isSmoothSheet_of_isSmoothEmbedding (ht k)) (htr' k))
    hsign (fun x y x' y' h h' => hno x y k x' y' h h') hy.symm
  rw [hel k, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoef
  rcases hsign x y hy.symm with h | h <;> rw [h] at hcoef <;> omega

end Kervaire

section SelfIntersections

variable {V M : Type*} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
  [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace EM M]
  [IsManifold 𝓘(ℝ, EM) ∞ M]
  {f : M → V} {γ γ' : ℝ → M}

theorem exists_regularHomotopy_cancel_pair
    (hdim : finrank ℝ EV = finrank ℝ EM + finrank ℝ EM) (h3 : 3 ≤ finrank ℝ EM)
    (hf : IsGenericImmersion EM 𝓘(ℝ, EV) f)
    (e : (EM × EM) ≃L[ℝ] EV) (oM : ManifoldOrientation EM M) (oN : NormalOrientation EM 𝓘(ℝ, EV) f)
    (hγ : IsEmbeddedArc EM γ) (hγ' : IsEmbeddedArc EM γ')
    (hdisj : Disjoint (γ '' Icc 0 1) (γ' '' Icc 0 1))
    (h01 : f (γ 0) = f (γ' 1)) (h10 : f (γ 1) = f (γ' 0))
    (hmiss : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z, f z = f (γ t) → z = γ t)
    (hmiss' : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z, f z = f (γ' t) → z = γ' t)
    (hsign : intersectionSign e oM oN f (γ 0) (γ' 1) =
      -intersectionSign e oM oN f (γ 1) (γ' 0))
    (hnull : (arcLoop hf.contMDiff.continuous hf.contMDiff.continuous hγ.contMDiff.continuous
      hγ'.contMDiff.continuous h01 h10).Homotopic (Path.refl _)) :
    ∃ H : ℝ → M → V,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM)) 𝓘(ℝ, EV) ∞ (uncurry H) ∧
      (∀ t x, Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) (H t) x)) ∧
      H 0 = f ∧
      IsGenericImmersion EM 𝓘(ℝ, EV) (H 1) ∧
      doublePoints (H 1) =
        doublePoints f \ {(γ 0, γ' 1), (γ' 1, γ 0), (γ 1, γ' 0), (γ' 0, γ 1)} := by
  classical
  have hfs := hf.contMDiff
  have htriple := hf.eq_or_eq_of_apply_eq
  have hfc := hfs.continuous
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact EM M
  have h4 : 4 < finrank ℝ EV := by omega
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have : Nonempty V := ⟨f (γ 0)⟩
  have : Nonempty M := ⟨γ 0⟩
  obtain ⟨A0⟩ := nonempty_ambient EV V
  obtain ⟨AM⟩ := nonempty_ambient EM M
  set K : Set M := γ '' Icc 0 1 with hK
  set K' : Set M := γ' '' Icc 0 1 with hK'
  have hKc : IsCompact K := isCompact_Icc.image hγ.contMDiff.continuous
  have hK'c : IsCompact K' := isCompact_Icc.image hγ'.contMDiff.continuous
  have h00' : γ 0 ≠ γ' 0 := fun h =>
    Set.disjoint_left.mp hdisj (mem_image_of_mem γ h0I) (h ▸ mem_image_of_mem γ' h0I)
  have h01' : γ 0 ≠ γ' 1 := fun h =>
    Set.disjoint_left.mp hdisj (mem_image_of_mem γ h0I) (h ▸ mem_image_of_mem γ' h1I)
  have h10' : γ 1 ≠ γ' 0 := fun h =>
    Set.disjoint_left.mp hdisj (mem_image_of_mem γ h1I) (h ▸ mem_image_of_mem γ' h0I)
  have h11' : γ 1 ≠ γ' 1 := fun h =>
    Set.disjoint_left.mp hdisj (mem_image_of_mem γ h1I) (h ▸ mem_image_of_mem γ' h1I)
  have hγ01 : γ 0 ≠ γ 1 := fun h => zero_ne_one (hγ.injOn h0I h1I h)
  have hγ'01 : γ' 0 ≠ γ' 1 := fun h => zero_ne_one (hγ'.injOn h0I h1I h)
  have injK : ∀ (δ δ'' : ℝ → M), IsEmbeddedArc EM δ → IsEmbeddedArc EM δ'' →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z, f z = f (δ t) → z = δ t) → f (δ 0) = f (δ'' 1) →
      f (δ 1) = f (δ'' 0) → δ 0 ≠ δ'' 1 → δ 1 ≠ δ'' 0 → δ'' 0 ≠ δ'' 1 → δ 1 ≠ δ'' 1 →
      InjOn f (δ '' Icc 0 1) := by
    rintro δ δ'' hδ hδ'' hm e1 e2 n1 n2 n3 n4 x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hxy
    have hends : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (0 : ℝ) 1 → t = 0 ∨ t = 1 := by
      intro t ht h
      rcases ht.1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      rcases ht.2.eq_or_lt with h2 | h2
      · exact Or.inr h2
      exact absurd ⟨h1, h2⟩ h
    by_cases hb' : b ∈ Ioo (0 : ℝ) 1
    · exact hm b hb' _ hxy
    by_cases ha' : a ∈ Ioo (0 : ℝ) 1
    · exact (hm a ha' _ hxy.symm).symm
    have key : f (δ 0) ≠ f (δ 1) := by
      intro h
      rcases htriple (δ 0) (δ 1) (δ'' 1) h (by rw [← h, e1]) with h1 | h1 | h1
      · exact zero_ne_one (hδ.injOn h0I h1I h1)
      · rcases htriple (δ 1) (δ'' 0) (δ'' 1) e2 (by rw [← e2, ← h, e1]) with h2 | h2 | h2
        · exact n2 h2
        · exact n3 h2
        · exact n4 h2
      · exact n1 h1
    rcases hends a ha ha' with rfl | rfl <;> rcases hends b hb hb' with rfl | rfl
    · rfl
    · exact absurd hxy key
    · exact absurd hxy.symm key
    · rfl
  have hinjK : InjOn f K := injK γ γ' hγ hγ' hmiss h01 h10 h01' h10' hγ'01 h11'
  have hinjK' : InjOn f K' := injK γ' γ hγ' hγ hmiss' h10.symm h01.symm h10'.symm h01'.symm
    hγ01 h11'.symm
  have locinj : ∀ x : M, ∃ u ∈ 𝓝 x, InjOn f u := by
    intro x
    set ch := chartAt EM x with hch
    have hs : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EM) ∞ ch.symm (ch x) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, EM)) (n := ∞) (x := x)).contMDiffAt
        (ch.open_target.mem_nhds (mem_chart_target EM x))
    have h1 : ContDiffAt ℝ ∞ (A0.e ∘ f ∘ ch.symm) (ch x) :=
      contMDiffAt_iff_contDiffAt.mp ((A0.contMDiff.comp hfs).contMDiffAt.comp _ hs)
    have h2 : Injective (fderiv ℝ (A0.e ∘ f ∘ ch.symm) (ch x)) := by
      intro a b hab
      rw [fderiv_comp_chart_symm A0 hfs x a, fderiv_comp_chart_symm A0 hfs x b] at hab
      exact mfderiv_chart_symm_injective x (hf.injective_mfderiv x (A0.injective_mfderiv _ hab))
    obtain ⟨u, hu, hui⟩ := exists_injOn_nhds_of_injective_fderiv
      (h1.hasStrictFDerivAt (by simp)) h2
    refine ⟨ch.source ∩ ch ⁻¹' u, inter_mem (ch.open_source.mem_nhds (mem_chart_source EM x))
      ((ch.continuousAt (mem_chart_source EM x)).preimage_mem_nhds hu), fun a ha b hb h => ?_⟩
    refine ch.injOn ha.1 hb.1 (hui ha.2 hb.2 ?_)
    change A0.e (f (ch.symm (ch a))) = A0.e (f (ch.symm (ch b)))
    rw [ch.left_inv ha.1, ch.left_inv hb.1, h]
  obtain ⟨N, hN, hNi⟩ := hinjK.exists_mem_nhdsSet hKc (fun x _ => hfc.continuousAt)
    fun x _ => locinj x
  obtain ⟨N', hN', hN'i⟩ := hinjK'.exists_mem_nhdsSet hK'c (fun x _ => hfc.continuousAt)
    fun x _ => locinj x
  set D : Set M := {x | ∃ y, y ≠ x ∧ f x = f y} with hD
  have hDfin : D.Finite := by
    have hP : {p : M × M | p.1 ≠ p.2 ∧ f p.1 = f p.2}.Finite := by
      have hcl : IsClosed {p : M × M | p.1 ≠ p.2 ∧ f p.1 = f p.2} := by
        refine isClosed_of_closure_subset fun p hp => ?_
        have h1 : f p.1 = f p.2 := closure_minimal (fun q hq => hq.2)
          (isClosed_eq (hfc.comp continuous_fst) (hfc.comp continuous_snd)) hp
        refine ⟨fun h => ?_, h1⟩
        obtain ⟨u, hu, hui⟩ := locinj p.1
        have h2 : u ×ˢ u ∈ 𝓝 p := by
          have h3 := prod_mem_nhds hu hu
          have h4 : (p.1, p.1) = p := Prod.ext rfl h
          rwa [h4] at h3
        obtain ⟨q, hqu, hq⟩ := mem_closure_iff_nhds.mp hp _ h2
        exact hq.1 (hui hqu.1 hqu.2 hq.2)
      refine hcl.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)
      rintro ⟨x, y⟩ ⟨hxy, hfxy⟩
      have hsur := hf.transverse x y hxy hfxy
      set a := chartAt EM x with ha
      set b := chartAt EM y with hb
      set G : EM × EM → EuclideanSpace ℝ (Fin A0.N) := fun w =>
        A0.e (f (a.symm w.1)) - A0.e (f (b.symm w.2)) with hG
      set w0 : EM × EM := (a x, b y) with hw0
      have h1 : ContDiffAt ℝ ∞ (A0.e ∘ f ∘ a.symm) (a x) :=
        contMDiffAt_iff_contDiffAt.mp ((A0.contMDiff.comp hfs).contMDiffAt.comp _
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EM)) (n := ∞) (x := x)).contMDiffAt
            (a.open_target.mem_nhds (mem_chart_target EM x))))
      have h2 : ContDiffAt ℝ ∞ (A0.e ∘ f ∘ b.symm) (b y) :=
        contMDiffAt_iff_contDiffAt.mp ((A0.contMDiff.comp hfs).contMDiffAt.comp _
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EM)) (n := ∞) (x := y)).contMDiffAt
            (b.open_target.mem_nhds (mem_chart_target EM y))))
      have hGs : ContDiffAt ℝ ∞ G w0 :=
        (h1.comp w0 contDiffAt_fst).sub (h2.comp w0 contDiffAt_snd)
      have d1 : HasFDerivAt (fun w : EM × EM => A0.e (f (a.symm w.1)))
          ((fderiv ℝ (A0.e ∘ f ∘ a.symm) (a x)).comp (ContinuousLinearMap.fst ℝ EM EM)) w0 :=
        HasFDerivAt.comp w0 (g := A0.e ∘ f ∘ a.symm) (f := Prod.fst)
          (h1.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_fst
      have d2 : HasFDerivAt (fun w : EM × EM => A0.e (f (b.symm w.2)))
          ((fderiv ℝ (A0.e ∘ f ∘ b.symm) (b y)).comp (ContinuousLinearMap.snd ℝ EM EM)) w0 :=
        HasFDerivAt.comp w0 (g := A0.e ∘ f ∘ b.symm) (f := Prod.snd)
          (h2.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd
      have hax : a.symm (a x) = x := a.left_inv (mem_chart_source EM x)
      have hby : b.symm (b y) = y := b.left_inv (mem_chart_source EM y)
      have hinj : Injective ((fderiv ℝ (A0.e ∘ f ∘ a.symm) (a x)).comp
          (ContinuousLinearMap.fst ℝ EM EM) - (fderiv ℝ (A0.e ∘ f ∘ b.symm) (b y)).comp
          (ContinuousLinearMap.snd ℝ EM EM)) := by
        refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
        set da : EM →L[ℝ] EM := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) a.symm (a x) with hda
        set db : EM →L[ℝ] EM := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) b.symm (b y) with hdb
        set di : EM →L[ℝ] EV := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f x with hdi
        set dj : EM →L[ℝ] EV := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f y with hdj
        have e1 := fderiv_comp_chart_symm A0 hfs x w.1
        have e2 := fderiv_comp_chart_symm A0 hfs y w.2
        have h3 : fderiv ℝ (A0.e ∘ f ∘ a.symm) (a x) w.1 =
            fderiv ℝ (A0.e ∘ f ∘ b.symm) (b y) w.2 := sub_eq_zero.mp hw
        rw [e1, e2] at h3
        have h4' : di (da w.1) = dj (db w.2) := by
          refine A0.injective_mfderiv (f x) (h3.trans ?_)
          rw [hfxy]
          rfl
        have hcr : Injective (crossingDerivative EM EM 𝓘(ℝ, EV) f f x y) := by
          have hd : finrank ℝ (EM × EM) = finrank ℝ EV := by
            rw [finrank_prod, hdim]
          exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
            (f := (crossingDerivative EM EM 𝓘(ℝ, EV) f f x y : EM × EM →ₗ[ℝ] EV))).mpr hsur
        have h5 : crossingDerivative EM EM 𝓘(ℝ, EV) f f x y (da w.1, -(db w.2)) =
            crossingDerivative EM EM 𝓘(ℝ, EV) f f x y 0 := by
          rw [map_zero]
          change di (da w.1) + dj (-(db w.2)) = 0
          rw [map_neg, h4', add_neg_cancel]
        have h6 := hcr h5
        have h7 : da w.1 = 0 := congrArg Prod.fst h6
        have h8 : db w.2 = 0 := neg_eq_zero.mp (congrArg Prod.snd h6)
        exact Prod.ext (mfderiv_chart_symm_injective x (h7.trans (map_zero da).symm))
          (mfderiv_chart_symm_injective y (h8.trans (map_zero db).symm))
      obtain ⟨u, hu, hui⟩ := exists_injOn_nhds_of_injective_fderiv
        ((hGs.hasStrictFDerivAt' (d1.sub d2) (by simp))) hinj
      obtain ⟨u', hu'sub, hu'o, hw0u⟩ := _root_.mem_nhds_iff.mp hu
      set O : Set (M × M) := (a.source ×ˢ b.source) ∩ (fun p => (a p.1, b p.2)) ⁻¹' u' with hO
      have hOo : IsOpen O :=
        (a.continuousOn.prodMap b.continuousOn).isOpen_inter_preimage
          (a.open_source.prod b.open_source) hu'o
      refine ⟨O, hOo, Subset.antisymm ?_ (singleton_subset_iff.mpr
        ⟨⟨⟨mem_chart_source EM x, mem_chart_source EM y⟩, hw0u⟩, hxy, hfxy⟩)⟩
      rintro ⟨m, n⟩ ⟨⟨⟨hm, hn⟩, hmu⟩, -, hmn⟩
      have hG0 : G w0 = 0 := by
        change A0.e (f (a.symm (a x))) - A0.e (f (b.symm (b y))) = 0
        rw [hax, hby, show f x = f y from hfxy, sub_self]
      have hG1 : G (a m, b n) = 0 := by
        change A0.e (f (a.symm (a m))) - A0.e (f (b.symm (b n))) = 0
        rw [a.left_inv hm, b.left_inv hn, show f m = f n from hmn, sub_self]
      have h := hui (hu'sub hmu) (hu'sub hw0u) (hG1.trans hG0.symm)
      exact Prod.ext (a.injOn hm (mem_chart_source EM x) (congrArg Prod.fst h))
        (b.injOn hn (mem_chart_source EM y) (congrArg Prod.snd h))
    refine (hP.image Prod.fst).subset ?_
    rintro x ⟨y, hyx, hxy⟩
    exact ⟨(x, y), ⟨Ne.symm hyx, hxy⟩, rfl⟩
  set D0 : Set M := D \ {γ 0, γ 1, γ' 0, γ' 1} with hD0
  have hD0c : IsClosed D0 := (hDfin.sdiff).isClosed
  have hKD : Disjoint K D0 := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨⟨y, hy, hxy⟩, hne⟩
    by_cases ht' : t ∈ Ioo (0 : ℝ) 1
    · exact hy (hmiss t ht' y hxy.symm)
    rcases ht.1.eq_or_lt with h | h
    · exact hne (Or.inl (by rw [← h]))
    rcases ht.2.eq_or_lt with h' | h'
    · exact hne (Or.inr (Or.inl (by rw [h'])))
    exact ht' ⟨h, h'⟩
  have hK'D : Disjoint K' D0 := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨⟨y, hy, hxy⟩, hne⟩
    by_cases ht' : t ∈ Ioo (0 : ℝ) 1
    · exact hy (hmiss' t ht' y hxy.symm)
    rcases ht.1.eq_or_lt with h | h
    · exact hne (Or.inr (Or.inr (Or.inl (by rw [← h]))))
    rcases ht.2.eq_or_lt with h' | h'
    · exact hne (Or.inr (Or.inr (Or.inr (by rw [h']; rfl))))
    exact ht' ⟨h, h'⟩
  obtain ⟨O1, O2, hO1, hO2, hKO1, hK'O2, hO12⟩ := SeparatedNhds.of_isCompact_isCompact hKc hK'c
    hdisj
  obtain ⟨Aset, hAo, hKA, hAcl, -⟩ := exists_open_between_and_isCompact_closure hKc
    ((hO1.inter (isOpen_interior (s := N))).inter hD0c.isOpen_compl) fun x hx =>
      ⟨⟨hKO1 hx, mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hN x hx)⟩,
        fun h => Set.disjoint_left.mp hKD hx h⟩
  obtain ⟨Bset, hBo, hKB, hBcl, -⟩ := exists_open_between_and_isCompact_closure hK'c
    ((hO2.inter (isOpen_interior (s := N'))).inter hD0c.isOpen_compl) fun x hx =>
      ⟨⟨hK'O2 hx, mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hN' x hx)⟩,
        fun h => Set.disjoint_left.mp hK'D hx h⟩
  have hclAB : Disjoint (closure Aset) (closure Bset) :=
    hO12.mono (fun x hx => (hAcl hx).1.1) fun x hx => (hBcl hx).1.1
  have hAinj : InjOn f (closure Aset) := hNi.mono fun x hx =>
    interior_subset (hAcl hx).1.2
  have hBinj : InjOn f (closure Bset) := hN'i.mono fun x hx =>
    interior_subset (hBcl hx).1.2
  set Z0 : Set V := f '' (Aset ∪ Bset)ᶜ with hZ0
  have hZ0c : IsClosed Z0 := ((hAo.union hBo).isClosed_compl.isCompact.image hfc).isClosed
  set V' : Opens V := ⟨Z0ᶜ, hZ0c.isOpen_compl⟩ with hV'
  set N1 : Opens M := ⟨Aset ∩ f ⁻¹' Z0ᶜ, hAo.inter (hZ0c.isOpen_compl.preimage hfc)⟩ with hN1
  set N2 : Opens M := ⟨Bset ∩ f ⁻¹' Z0ᶜ, hBo.inter (hZ0c.isOpen_compl.preimage hfc)⟩ with hN2
  have hABd : ∀ x, x ∈ Aset → x ∈ Bset → False := fun x h1 h2 =>
    Set.disjoint_left.mp hclAB (subset_closure h1) (subset_closure h2)
  have harcV : ∀ (δ δ'' : ℝ → M), IsEmbeddedArc EM δ → IsEmbeddedArc EM δ'' →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z, f z = f (δ t) → z = δ t) → f (δ 0) = f (δ'' 1) →
      f (δ 1) = f (δ'' 0) → δ 0 ≠ δ'' 1 → δ 1 ≠ δ'' 0 → ∀ (C C' : Set M),
      δ '' Icc 0 1 ⊆ C → δ'' '' Icc 0 1 ⊆ C' → ∀ t ∈ Icc (0 : ℝ) 1, f (δ t) ∉ f '' (C ∪ C')ᶜ := by
    rintro δ δ'' hδ hδ'' hm e1 e2 n1 n2 C C' hC hC' t ht ⟨z, hz, hzf⟩
    have hzC : z ∉ C := fun h => hz (Or.inl h)
    have hzC' : z ∉ C' := fun h => hz (Or.inr h)
    have hzt : z ≠ δ t := fun h => hzC (h ▸ hC (mem_image_of_mem δ ht))
    by_cases ht' : t ∈ Ioo (0 : ℝ) 1
    · exact hzt (hm t ht' z hzf)
    have key : ∀ a b : M, a ∈ C → b ∈ C' → f a = f b → a ≠ b → f z ≠ f a := by
      intro a b ha hb hab hne h
      rcases htriple z a b h hab with h1 | h1 | h1
      · exact hzC (h1 ▸ ha)
      · exact hne h1
      · exact hzC' (h1 ▸ hb)
    rcases ht.1.eq_or_lt with h | h
    · subst h
      exact key _ _ (hC (mem_image_of_mem δ h0I)) (hC' (mem_image_of_mem δ'' h1I)) e1 n1 hzf
    rcases ht.2.eq_or_lt with h' | h'
    · subst h'
      exact key _ _ (hC (mem_image_of_mem δ h1I)) (hC' (mem_image_of_mem δ'' h0I)) e2 n2 hzf
    exact ht' ⟨h, h'⟩
  have hγN : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ N1 := fun t ht =>
    ⟨hKA (mem_image_of_mem γ ht), harcV γ γ' hγ hγ' hmiss h01 h10 h01' h10' Aset Bset hKA hKB t ht⟩
  have hγ'N : ∀ t ∈ Icc (0 : ℝ) 1, γ' t ∈ N2 := by
    intro t ht
    refine ⟨hKB (mem_image_of_mem γ' ht), ?_⟩
    have h := harcV γ' γ hγ' hγ hmiss' h10.symm h01.symm h10'.symm h01'.symm Bset Aset hKB hKA t ht
    rwa [union_comm] at h
  have clampArc : ∀ (δ : ℝ → M), IsEmbeddedArc EM δ → ∀ (W : Opens M),
      (∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ W) → ∃ δ1 : ℝ → W, IsEmbeddedArc EM δ1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (δ1 t).1 = δ t := by
    intro δ hδ W hW
    have hWo : IsOpen (δ ⁻¹' W) := W.isOpen.preimage hδ.contMDiff.continuous
    obtain ⟨ε, hε, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hWo
      (show Icc (0 : ℝ) 1 ⊆ δ ⁻¹' W from hW)
    obtain ⟨cl, hcl, hcid, hcr⟩ := exists_smooth_clamp (δ := ε) hε
    set τ : ℝ → ℝ := fun t => (cl (2 * t - 1) + 1) / 2 with hτ
    have hτs : ContDiff ℝ ∞ τ :=
      ((hcl.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
        contDiff_const).div_const 2
    have hτid : ∀ t ∈ Ioo (-(ε / 2)) (1 + ε / 2), τ t = t := by
      intro t ht
      have h := hcid (2 * t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      change (cl (2 * t - 1) + 1) / 2 = t
      rw [h]
      ring
    have hτW : ∀ t, δ (τ t) ∈ W := by
      intro t
      have h := hcr (2 * t - 1)
      refine hsub (mem_cthickening_of_dist_le (τ t) (max 0 (min (τ t) 1)) ε _
        ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩ ?_)
      have h1 : -ε ≤ τ t := by
        change -ε ≤ (cl (2 * t - 1) + 1) / 2
        linarith [h.1]
      have h2 : τ t ≤ 1 + ε := by
        change (cl (2 * t - 1) + 1) / 2 ≤ 1 + ε
        linarith [h.2]
      rw [Real.dist_eq, abs_le]
      rcases le_total (τ t) 0 with h3 | h3
      · rw [max_eq_left (le_trans (min_le_left _ _) h3)]
        constructor <;> linarith
      rcases le_total (τ t) 1 with h4' | h4'
      · rw [min_eq_left h4', max_eq_right h3, sub_self]
        constructor <;> linarith
      · rw [min_eq_right h4', max_eq_right zero_le_one]
        constructor <;> linarith
    set δ1 : ℝ → W := fun t => ⟨δ (τ t), hτW t⟩ with hδ1
    have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) ∞ δ1 := fun t =>
      (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ((hδ.contMDiff.comp hτs.contMDiff) t)
    have hIoo : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (-(ε / 2)) (1 + ε / 2) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hval : ∀ t ∈ Icc (0 : ℝ) 1, (δ1 t).1 = δ t := fun t ht =>
      congrArg δ (hτid t (hIoo t ht))
    refine ⟨δ1, ⟨hsm, fun a ha b hb h => ?_, fun t ht h => ?_⟩, hval⟩
    · refine hδ.injOn ha hb ?_
      rw [← hval a ha, ← hval b hb, h]
    refine hδ.mfderiv_ne t ht ?_
    have h1 := mfderiv_comp t (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EM)) (I'' := 𝓘(ℝ, EM))
      (g := (Subtype.val : W → M)) (f := δ1)
      (mfderiv_subtype_val_id (E := EM) W (δ1 t)).1 (hsm.mdifferentiableAt (by simp))
    have h2 : ((Subtype.val : W → M) ∘ δ1) =ᶠ[𝓝 t] δ := by
      filter_upwards [isOpen_Ioo.mem_nhds (hIoo t ht)] with a ha
      exact congrArg δ (hτid a ha)
    rw [h2.mfderiv_eq] at h1
    refine h1.trans ?_
    rw [h]
    exact ContinuousLinearMap.comp_zero _
  obtain ⟨γ1, hγ1, hγ1v⟩ := clampArc γ hγ N1 hγN
  obtain ⟨γ2, hγ2, hγ2v⟩ := clampArc γ' hγ' N2 hγ'N
  set j1 : N1 → V' := fun x => ⟨f x.1, x.2.2⟩ with hj1
  set j2 : N2 → V' := fun x => ⟨f x.1, x.2.2⟩ with hj2
  have valV : ∀ v : V', _ := fun v => mfderiv_subtype_val_id (E := EV) V' v
  have sheet : ∀ (C C' : Set M), IsOpen C → Disjoint (closure C) (closure C') →
      (Aset ∪ Bset = C ∪ C') → InjOn f (closure C) → ∀ (W : Opens M),
      (W : Set M) = C ∩ f ⁻¹' Z0ᶜ → ∀ (k : W → V'), (∀ x, (k x).1 = f x.1) →
      IsSmoothSheet EM EV k ∧ IsClosed (range k) ∧
        ∀ x : W, (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) k x) =
          mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f x.1 := by
    intro C C' hC hCC hAB hinj W hW k hk
    have hks : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ k := by
      intro x
      refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
      have h : (Subtype.val ∘ k) = f ∘ (Subtype.val : W → M) := funext hk
      rw [h]
      exact hfs.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt
    have hkd : ∀ x : W, (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) k x) =
        mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f x.1 := by
      intro x
      have h := mfderiv_comp x (g := (Subtype.val : V' → V)) (f := k) (valV (k x)).1
        (hks.mdifferentiableAt (by simp))
      have h' := mfderiv_comp x (g := f) (f := (Subtype.val : W → M))
        (hfs.mdifferentiableAt (by simp)) (mfderiv_subtype_val_id (E := EM) W x).1
      have e : (Subtype.val ∘ k) = f ∘ (Subtype.val : W → M) := funext hk
      rw [e] at h
      refine ContinuousLinearMap.ext fun v => ?_
      have h1 := (DFunLike.congr_fun h v).trans (DFunLike.congr_fun (valV (k x)).2 _)
      have h2 := (DFunLike.congr_fun h' v).trans (congrArg (fun a => (show EM →L[ℝ] EV from
        mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f x.1) a)
        (DFunLike.congr_fun (mfderiv_subtype_val_id (E := EM) W x).2 v))
      exact h1.symm.trans h2
    have hmemC : ∀ x : W, x.1 ∈ C := fun x => by
      have h : x.1 ∈ (W : Set M) := x.2
      rw [hW] at h
      exact h.1
    have hcl : IsCompact (closure C) := isClosed_closure.isCompact
    have hemb : IsEmbedding fun x : closure C => f x.1 := by
      have : CompactSpace (closure C) := isCompact_iff_compactSpace.mp hcl
      exact ((hfc.comp continuous_subtype_val).isClosedEmbedding
        fun a b h => Subtype.ext (hinj a.2 b.2 h)).isEmbedding
    have hkemb : IsEmbedding k := by
      set inc : W → closure C := fun x => ⟨x.1, subset_closure (hmemC x)⟩ with hinc
      have h1 : IsEmbedding inc := IsEmbedding.subtypeVal.codRestrict _ _
      have h2 : IsEmbedding (Subtype.val ∘ k) := by
        have e : (Subtype.val ∘ k) = (fun x : closure C => f x.1) ∘ inc := funext hk
        rw [e]
        exact hemb.comp h1
      exact IsEmbedding.of_comp hks.continuous continuous_subtype_val h2
    refine ⟨⟨hks, hkemb, fun x a b hab => ?_⟩, ?_, hkd⟩
    · refine hf.injective_mfderiv x.1 ?_
      exact (DFunLike.congr_fun (hkd x) a).symm.trans (hab.trans (DFunLike.congr_fun (hkd x) b))
    have hr : range k = (Subtype.val : V' → V) ⁻¹' (f '' closure C) := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, subset_closure (hmemC x), (hk x).symm⟩
      · rintro ⟨x, hx, hxv⟩
        have hxC : x ∈ C := by
          by_contra h
          refine v.2 ⟨x, fun h' => ?_, hxv⟩
          rw [hAB] at h'
          rcases h' with h' | h'
          · exact h h'
          · exact Set.disjoint_left.mp hCC hx (subset_closure h')
        have hxW : x ∈ W := by
          change x ∈ (W : Set M)
          rw [hW]
          refine ⟨hxC, ?_⟩
          change f x ∈ Z0ᶜ
          rw [hxv]
          exact v.2
        exact ⟨⟨x, hxW⟩, Subtype.ext ((hk _).trans hxv)⟩
    rw [hr]
    exact (hcl.image hfc).isClosed.preimage continuous_subtype_val
  obtain ⟨hs1, hc1, hd1⟩ := sheet Aset Bset hAo hclAB rfl hAinj N1 rfl j1 fun _ => rfl
  obtain ⟨hs2, hc2, hd2⟩ := sheet Bset Aset hBo hclAB.symm (union_comm _ _) hBinj N2 rfl j2
    fun _ => rfl
  have hcross : ∀ (x : N1) (y : N2), crossingDerivative EM EM 𝓘(ℝ, EV) j1 j2 x y =
      crossingDerivative EM EM 𝓘(ℝ, EV) f f x.1 y.1 := fun x y =>
    congrArg₂ ContinuousLinearMap.coprod (hd1 x) (hd2 y)
  have hne12 : ∀ (x : N1) (y : N2), x.1 ≠ y.1 := fun x y h => hABd x.1 x.2.1 (h ▸ y.2.1)
  have htr12 : IsTransverse EM EM 𝓘(ℝ, EV) j1 j2 := by
    intro x y h
    rw [hcross]
    exact hf.transverse x.1 y.1 (hne12 x y) (congrArg Subtype.val h)
  have hmeet : ∀ x y : M, x ∈ Aset → y ∈ Bset → f x = f y →
      (x = γ 0 ∧ y = γ' 1) ∨ (x = γ 1 ∧ y = γ' 0) := by
    intro x y hx hy hxy
    have hxy' : x ≠ y := fun h => hABd x hx (h ▸ hy)
    have hxD : x ∈ D := ⟨y, hxy'.symm, hxy⟩
    have hyD : y ∈ D := ⟨x, hxy', hxy.symm⟩
    have hxe : x ∈ ({γ 0, γ 1, γ' 0, γ' 1} : Set M) := by
      by_contra h
      exact (hAcl (subset_closure hx)).2 ⟨hxD, h⟩
    have hye : y ∈ ({γ 0, γ 1, γ' 0, γ' 1} : Set M) := by
      by_contra h
      exact (hBcl (subset_closure hy)).2 ⟨hyD, h⟩
    have hxγ : x = γ 0 ∨ x = γ 1 := by
      rcases hxe with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hABd x hx (h ▸ hKB (mem_image_of_mem γ' h0I))).elim
      · exact (hABd x hx (h ▸ hKB (mem_image_of_mem γ' h1I))).elim
    have hyγ : y = γ' 0 ∨ y = γ' 1 := by
      rcases hye with h | h | h | h
      · exact (hABd y (h ▸ hKA (mem_image_of_mem γ h0I)) hy).elim
      · exact (hABd y (h ▸ hKA (mem_image_of_mem γ h1I)) hy).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases hxγ with rfl | rfl <;> rcases hyγ with rfl | rfl
    · rcases htriple (γ 0) (γ' 0) (γ' 1) hxy (hxy.symm.trans h01) with h | h | h
      · exact (h00' h).elim
      · exact (hγ'01 h).elim
      · exact (h01' h).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases htriple (γ 1) (γ' 1) (γ' 0) hxy (hxy.symm.trans h10) with h | h | h
      · exact (h11' h).elim
      · exact (hγ'01 h.symm).elim
      · exact (h10' h).elim
  have hπV : ∀ v : V', Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Z0ᶜ, V)) v) := fun v =>
    injective_fundamentalGroup_compl_subset A0 AM hfs hZ0c (image_subset_range _ _) h4
      (by omega) v
  set oM1 : ManifoldOrientation EM N1 :=
    { sign := fun x => oM.sign x.1
      compatible := by
        intro x
        have h1 := (continuous_subtype_val (p := fun m => m ∈ N1)).continuousAt.eventually
          (oM.compatible x.1)
        have h3 : ∀ᶠ y : N1 in 𝓝 x, y.1 ∈ (chartAt EM x.1).source :=
          continuous_subtype_val.continuousAt.preimage_mem_nhds
            ((chartAt EM x.1).open_source.mem_nhds (mem_chart_source EM x.1))
        filter_upwards [h1, h3] with y h1 h3
        have e1 : (show EM →L[ℝ] EM from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) (chartAt EM x) y) =
            mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) (chartAt EM x.1) y.1 :=
          mfderiv_chart_restrict (E := EM) (g := (Subtype.val : N1 → M)) (y0 := x.1)
            (mfderiv_subtype_val_id (E := EM) N1 y) h3 (ch := chartAt EM x)
            (Eventually.of_forall fun _ => rfl)
        rw [e1]
        exact h1 } with hoM1
  set oN2 : NormalOrientation EM 𝓘(ℝ, EV) j2 :=
    { sign := fun x => oN.sign x.1
      compatible := by
        intro x
        have h1 := (continuous_subtype_val (p := fun m => m ∈ N2)).continuousAt.eventually
          (oN.compatible x.1)
        have h3 : ∀ᶠ y : N2 in 𝓝 x, y.1 ∈ (chartAt EM x.1).source :=
          continuous_subtype_val.continuousAt.preimage_mem_nhds
            ((chartAt EM x.1).open_source.mem_nhds (mem_chart_source EM x.1))
        have h4' : ∀ᶠ y : N2 in 𝓝 x, f y.1 ∈ (chartAt EV (f x.1)).source :=
          (hfc.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
            ((chartAt EV (f x.1)).open_source.mem_nhds (mem_chart_source EV _))
        filter_upwards [h1, h3, h4'] with y h1 h3 h4'
        have e1 : (show EV →L[ℝ] EV from
            mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV (j2 x)) (j2 y)) =
            mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV (j2 x).1) (j2 y).1 :=
          mfderiv_chart_restrict (E := EV) (g := (Subtype.val : V' → V)) (y0 := (j2 x).1)
            (valV (j2 y)) h4' (ch := chartAt EV (j2 x)) (Eventually.of_forall fun _ => rfl)
        have e2 : (show EM →L[ℝ] EM from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) (chartAt EM x) y) =
            mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) (chartAt EM x.1) y.1 :=
          mfderiv_chart_restrict (E := EM) (g := (Subtype.val : N2 → M)) (y0 := x.1)
            (mfderiv_subtype_val_id (E := EM) N2 y) h3 (ch := chartAt EM x)
            (Eventually.of_forall fun _ => rfl)
        rw [e1, e2]
        exact h1 } with hoN2
  have hsgn : ∀ (x : N1) (y : N2), intersectionSign e oM1 oN2 j1 x y =
      intersectionSign e oM oN f x.1 y.1 := by
    intro x y
    change (oM.sign x.1 : ℤ) * oN.sign y.1 * (SignType.sign _ : ℤ) =
      (oM.sign x.1 : ℤ) * oN.sign y.1 * (SignType.sign _ : ℤ)
    rw [hcross x y]
  have e10 : (γ1 0).1 = γ 0 := hγ1v 0 h0I
  have e11 : (γ1 1).1 = γ 1 := hγ1v 1 h1I
  have e20 : (γ2 0).1 = γ' 0 := hγ2v 0 h0I
  have e21 : (γ2 1).1 = γ' 1 := hγ2v 1 h1I
  have k01 : j1 (γ1 0) = j2 (γ2 1) := Subtype.ext (by
    change f (γ1 0).1 = f (γ2 1).1
    rw [e10, e21]
    exact h01)
  have k10 : j1 (γ1 1) = j2 (γ2 0) := Subtype.ext (by
    change f (γ1 1).1 = f (γ2 0).1
    rw [e11, e20]
    exact h10)
  have km : ∀ t ∈ Ioo (0 : ℝ) 1, j1 (γ1 t) ∉ range j2 := by
    rintro t ht ⟨y, hy⟩
    have htI := Ioo_subset_Icc_self ht
    have h : f y.1 = f (γ t) := by
      have h := congrArg Subtype.val hy
      change f y.1 = f (γ1 t).1 at h
      rwa [hγ1v t htI] at h
    have h2 := hmiss t ht _ h
    exact hABd y.1 (h2 ▸ hKA (mem_image_of_mem γ htI)) y.2.1
  have km' : ∀ t ∈ Ioo (0 : ℝ) 1, j2 (γ2 t) ∉ range j1 := by
    rintro t ht ⟨x, hx⟩
    have htI := Ioo_subset_Icc_self ht
    have h : f x.1 = f (γ' t) := by
      have h := congrArg Subtype.val hx
      change f x.1 = f (γ2 t).1 at h
      rwa [hγ2v t htI] at h
    have h2 := hmiss' t ht _ h
    exact hABd x.1 x.2.1 (h2 ▸ hKB (mem_image_of_mem γ' htI))
  have ksign : intersectionSign e oM1 oN2 j1 (γ1 0) (γ2 1) =
      -intersectionSign e oM1 oN2 j1 (γ1 1) (γ2 0) := by
    rw [hsgn, hsgn, e10, e11, e20, e21]
    exact hsign
  have knull : (arcLoop hs1.isEmbedding.continuous hs2.isEmbedding.continuous
      hγ1.contMDiff.continuous hγ2.contMDiff.continuous k01 k10).Homotopic (Path.refl _) := by
    set ℓ := arcLoop hs1.isEmbedding.continuous hs2.isEmbedding.continuous
      hγ1.contMDiff.continuous hγ2.contMDiff.continuous k01 k10 with hℓ
    have hbase : f (γ 0) = (j1 (γ1 0)).1 := by
      change f (γ 0) = f (γ1 0).1
      rw [e10]
    have himg : (ℓ.map (continuous_subtype_val : Continuous (Subtype.val : V' → V))) =
        (arcLoop hf.contMDiff.continuous hf.contMDiff.continuous hγ.contMDiff.continuous
          hγ'.contMDiff.continuous h01 h10).cast hbase.symm hbase.symm := by
      ext t
      change (ℓ t).1 = (arcLoop hf.contMDiff.continuous hf.contMDiff.continuous
        hγ.contMDiff.continuous hγ'.contMDiff.continuous h01 h10) t
      rw [hℓ, arcLoop, arcLoop, Path.trans_apply, Path.trans_apply]
      split_ifs with h
      · have htI : 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
        change f (γ1 (2 * t)).1 = f (γ (2 * t))
        rw [hγ1v _ htI]
      · have htI : 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [not_le.mp h], by linarith [t.2.2]⟩
        change f (γ2 (2 * t - 1)).1 = f (γ' (2 * t - 1))
        rw [hγ2v _ htI]
    have h1 : (ℓ.map (continuous_subtype_val : Continuous (Subtype.val : V' → V))).Homotopic
        (Path.refl (j1 (γ1 0)).1) := by
      rw [himg]
      have h := hnull.pathCast hbase.symm hbase.symm
      have e : (Path.refl (f (γ 0))).cast hbase.symm hbase.symm = Path.refl (j1 (γ1 0)).1 := by
        ext t
        exact hbase
      rwa [e] at h
    refine Path.Homotopic.Quotient.exact ?_
    have h2 : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Z0ᶜ, V))
        (j1 (γ1 0)) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1 :=
      congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h1)
    exact congrArg FundamentalGroup.toPath (hπV (j1 (γ1 0)) (h2.trans (map_one _).symm))
  obtain ⟨F', hF's, hF'0, hF'c, -, hF'im⟩ := exists_isotopy_cancel_pair_sheet
    (V := V') (M := N1) (N := N2) (i := j1) (j := j2) (γ := γ1) (γ' := γ2)
    (show finrank ℝ EV = finrank ℝ EM + finrank ℝ EM from hdim) (by omega) h3 hs1 hc1 hs2 hc2
    htr12 (fun h => by omega) e oM1 oN2 hγ1 hγ2 k01 k10 km km' ksign knull
  have : Nonempty V' := ⟨j1 (γ1 0)⟩
  obtain ⟨F, hFs, hF0, hFc, hFZ, hFsl, hFout⟩ := exists_extend_isotopy (E := EV) V' F' hF's
    hF'0 hF'c
  have hdisj12 : F'.slice 1 '' range j1 ∩ range j2 = ∅ := by
    rw [hF'im]
    refine eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hne⟩ := hv
    have hfxy : f x.1 = f y.1 := congrArg Subtype.val (hx.trans hy.symm)
    rcases hmeet x.1 y.1 x.2.1 y.2.1 hfxy with ⟨h1, -⟩ | ⟨h1, -⟩
    · refine hne (Or.inl (hx.symm.trans (Subtype.ext ?_)))
      change f x.1 = f (γ1 0).1
      rw [h1, e10]
    · refine hne (Or.inr (hx.symm.trans (Subtype.ext ?_)))
      change f x.1 = f (γ1 1).1
      rw [h1, e11]
  set σ : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one (Real.smoothTransition t) with hσ
  have hσs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ σ := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) :=
      contMDiffOn_projIcc
    refine contMDiffOn_univ.mp (h1.comp Real.smoothTransition.contDiff.contMDiff.contMDiffOn ?_)
    exact fun t _ => ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσ0 : σ 0 = 0 := by
    change projIcc 0 1 zero_le_one (Real.smoothTransition 0) = 0
    rw [Real.smoothTransition.zero, projIcc_left]
    rfl
  have hσ1 : σ 1 = 1 := by
    change projIcc 0 1 zero_le_one (Real.smoothTransition 1) = 1
    rw [Real.smoothTransition.one, projIcc_right]
    rfl
  set H : ℝ → M → V := fun t x => if x ∈ Aset then F.slice (σ t) (f x) else f x with hH
  have hsupp : ∀ (a : unitInterval) (v : V), v ∉ F.support → F.slice a v = v := by
    intro a v hv
    by_contra h
    exact hv (subset_closure ⟨a, by rw [hF0]; exact h⟩)
  set C : Set M := closure Aset ∩ f ⁻¹' F.support with hC
  have hCc : IsClosed C := isClosed_closure.inter (isClosed_closure.preimage hfc)
  have hCA : C ⊆ Aset := by
    rintro x ⟨hx, hxs⟩
    by_contra h
    refine hFZ hxs ⟨x, fun h' => ?_, rfl⟩
    rcases h' with h' | h'
    · exact h h'
    · exact Set.disjoint_left.mp hclAB hx (subset_closure h')
  have hHout : ∀ t x, x ∉ C → H t x = f x := by
    intro t x hx
    change (if x ∈ Aset then F.slice (σ t) (f x) else f x) = f x
    split_ifs with h
    · exact hsupp _ _ fun hs => hx ⟨subset_closure h, hs⟩
    · rfl
  have hHin : ∀ t x, x ∈ Aset → H t x = F.slice (σ t) (f x) := fun t x h => ite_eq_left h
  have hHnot : ∀ t x, x ∉ Aset → H t x = f x := fun t x h => ite_eq_right h
  obtain ⟨F1, -⟩ := F.contMDiff_of_isSmooth (I := 𝓘(ℝ, EV)) hFs
  have hHs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM)) 𝓘(ℝ, EV) ∞ (uncurry H) := by
    rintro ⟨t, x⟩
    by_cases hx : x ∈ Aset
    · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM)) ((𝓡∂ 1).prod 𝓘(ℝ, EV)) ∞
          (fun p : ℝ × M => (σ p.1, f p.2)) (t, x) :=
        ((hσs.contMDiffAt).comp (t, x) contMDiffAt_fst).prodMk
          ((hfs.contMDiffAt).comp (t, x) contMDiffAt_snd)
      have h2 := contMDiff_snd.contMDiffAt.comp (t, x) ((F1.contMDiffAt).comp (t, x) h1)
      refine h2.congr_of_eventuallyEq ?_
      have h3 : ∀ᶠ p : ℝ × M in 𝓝 (t, x), p.2 ∈ Aset :=
        continuous_snd.continuousAt.preimage_mem_nhds (hAo.mem_nhds hx)
      filter_upwards [h3] with p hp
      exact hHin p.1 p.2 hp
    · have hxC : x ∉ C := fun h => hx (hCA h)
      refine ((hfs.contMDiffAt).comp (t, x) contMDiffAt_snd).congr_of_eventuallyEq ?_
      have h3 : ∀ᶠ p : ℝ × M in 𝓝 (t, x), p.2 ∉ C :=
        continuous_snd.continuousAt.preimage_mem_nhds (hCc.isOpen_compl.mem_nhds (show x ∈ Cᶜ from hxC))
      filter_upwards [h3] with p hp
      exact hHout p.1 p.2 hp
  have hHd : ∀ t x, Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) (H t) x) := by
    intro t x
    by_cases hx : x ∈ Aset
    · have h1 : H t =ᶠ[𝓝 x] F.slice (σ t) ∘ f := by
        filter_upwards [hAo.mem_nhds hx] with y hy
        exact hHin t y hy
      have hF1s := F.contMDiff_slice (I := 𝓘(ℝ, EV)) hFs (σ t)
      have hF1d : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (F.slice (σ t)) (f x) :=
        hF1s.1.mdifferentiableAt (by simp)
      have hF1d' : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (F.slice (σ t)).symm
          (F.slice (σ t) (f x)) := hF1s.2.mdifferentiableAt (by simp)
      have h3' := mfderiv_comp x (g := F.slice (σ t)) (f := f) hF1d
        (hfs.mdifferentiableAt (by simp))
      have h4' := mfderiv_comp (f x) (g := (F.slice (σ t)).symm) (f := F.slice (σ t)) hF1d' hF1d
      have h6 : ((F.slice (σ t)).symm ∘ F.slice (σ t) : V → V) = id :=
        funext (F.slice (σ t)).symm_apply_apply
      rw [h6, mfderiv_id] at h4'
      rw [h1.mfderiv_eq]
      intro a b hab
      have h7 := (DFunLike.congr_fun h3' a).symm.trans (hab.trans (DFunLike.congr_fun h3' b))
      refine hf.injective_mfderiv x ?_
      exact (DFunLike.congr_fun h4' _).trans ((congrArg _ h7).trans (DFunLike.congr_fun h4' _).symm)
    · have hxC : x ∉ C := fun h => hx (hCA h)
      have h1 : H t =ᶠ[𝓝 x] f := by
        filter_upwards [hCc.isOpen_compl.mem_nhds (show x ∈ Cᶜ from hxC)] with y hy
        exact hHout t y hy
      rw [h1.mfderiv_eq]
      exact hf.injective_mfderiv x
  have hH0 : H 0 = f := by
    funext x
    change (if x ∈ Aset then F.slice (σ 0) (f x) else f x) = f x
    rw [hσ0, hF0]
    split_ifs <;> rfl
  have hF1V : ∀ v : V, v ∉ Z0 → F.slice 1 v ∉ Z0 := by
    intro v hv
    rw [show v = (⟨v, hv⟩ : V').1 from rfl, hFsl]
    exact (F'.slice 1 ⟨v, hv⟩).2
  have hF1Z : ∀ v ∈ Z0, F.slice 1 v = v := fun v hv => hFout 1 v fun h => h hv
  have hH1A : ∀ x ∈ Aset, H 1 x = F.slice 1 (f x) := fun x hx => by
    rw [hHin 1 x hx, hσ1]
  have hrem : ∀ x y : M, ((x, y) ∈ ({(γ 0, γ' 1), (γ' 1, γ 0), (γ 1, γ' 0), (γ' 0, γ 1)} :
      Set (M × M))) → (x ∈ Aset ∧ y ∈ Bset ∨ x ∈ Bset ∧ y ∈ Aset) ∧ f x ∉ Z0 := by
    intro x y h
    have v0 := (hγN 0 h0I).2
    have v1 := (hγN 1 h1I).2
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl ⟨hKA (mem_image_of_mem γ h0I), hKB (mem_image_of_mem γ' h1I)⟩, v0⟩
    · exact ⟨Or.inr ⟨hKB (mem_image_of_mem γ' h1I), hKA (mem_image_of_mem γ h0I)⟩, h01 ▸ v0⟩
    · exact ⟨Or.inl ⟨hKA (mem_image_of_mem γ h1I), hKB (mem_image_of_mem γ' h0I)⟩, v1⟩
    · exact ⟨Or.inr ⟨hKB (mem_image_of_mem γ' h0I), hKA (mem_image_of_mem γ h1I)⟩, h10 ▸ v1⟩
  have hABpair : ∀ x y : M, x ∈ Aset → y ∈ Bset → f x = f y →
      (x, y) ∈ ({(γ 0, γ' 1), (γ' 1, γ 0), (γ 1, γ' 0), (γ' 0, γ 1)} : Set (M × M)) := by
    intro x y hx hy h
    rcases hmeet x y hx hy h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hswap : ∀ x y : M, (x, y) ∈ ({(γ 0, γ' 1), (γ' 1, γ 0), (γ 1, γ' 0), (γ' 0, γ 1)} :
      Set (M × M)) → (y, x) ∈ ({(γ 0, γ' 1), (γ' 1, γ 0), (γ 1, γ' 0), (γ' 0, γ 1)} :
      Set (M × M)) := by
    intro x y h
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hmixed : ∀ x y : M, x ∈ Aset → y ∉ Aset → H 1 x = H 1 y →
      H 1 x = f x ∧ H 1 y = f y ∧ f x = f y := by
    intro x y hx hy h
    rw [hH1A x hx, hHnot 1 y hy] at h
    by_cases hfy : f y ∈ Z0
    · have hfx : f x ∈ Z0 := by
        by_contra hfx
        exact hF1V _ hfx (h ▸ hfy)
      have e := hF1Z _ hfx
      exact ⟨(hH1A x hx).trans e, hHnot 1 y hy, e.symm.trans h⟩
    · have hfx : f x ∉ Z0 := by
        intro hfx
        rw [hF1Z _ hfx] at h
        exact hfy (h ▸ hfx)
      have hyB : y ∈ Bset := by
        by_contra hyB
        exact hfy ⟨y, fun h' => h'.elim hy hyB, rfl⟩
      set x' : N1 := ⟨x, hx, hfx⟩ with hx'
      set y' : N2 := ⟨y, hyB, hfy⟩ with hy'
      have h1 : F'.slice 1 (j1 x') = j2 y' := Subtype.ext ((hFsl 1 (j1 x')).symm.trans h)
      exact (eq_empty_iff_forall_notMem.mp hdisj12 (j2 y')
        ⟨⟨j1 x', mem_range_self _, h1⟩, mem_range_self _⟩).elim
  have hxA : ∀ x y : M, x ∈ Aset → x ≠ y → H 1 x = H 1 y → y ∉ Aset := by
    intro x y hx hxy h hy
    rw [hH1A x hx, hH1A y hy] at h
    exact hxy (hAinj (subset_closure hx) (subset_closure hy) ((F.slice 1).injective h))
  have hdp : doublePoints (H 1) =
      doublePoints f \ {(γ 0, γ' 1), (γ' 1, γ 0), (γ 1, γ' 0), (γ' 0, γ 1)} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hxy, h⟩
      change x ≠ y at hxy
      change H 1 x = H 1 y at h
      have key : f x = f y ∧ (H 1 x = f x ∧ H 1 y = f y) := by
        by_cases hx : x ∈ Aset
        · obtain ⟨h1, h2, h3'⟩ := hmixed x y hx (hxA x y hx hxy h) h
          exact ⟨h3', h1, h2⟩
        by_cases hy : y ∈ Aset
        · obtain ⟨h1, h2, h3'⟩ := hmixed y x hy (hxA y x hy hxy.symm h.symm) h.symm
          exact ⟨h3'.symm, h2, h1⟩
        rw [hHnot 1 x hx, hHnot 1 y hy] at h
        exact ⟨h, hHnot 1 x hx, hHnot 1 y hy⟩
      refine ⟨⟨hxy, key.1⟩, fun hr => ?_⟩
      obtain ⟨hAB, hfx⟩ := hrem x y hr
      rcases hAB with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have h1 := key.2.1
        rw [hH1A x hx] at h1
        have hfy : f y ∉ Z0 := key.1 ▸ hfx
        set x' : N1 := ⟨x, hx, hfx⟩ with hx'
        set y' : N2 := ⟨y, hy, hfy⟩ with hy'
        have h2 : F'.slice 1 (j1 x') = j2 y' :=
          Subtype.ext ((hFsl 1 (j1 x')).symm.trans (h1.trans key.1))
        exact eq_empty_iff_forall_notMem.mp hdisj12 (j2 y')
          ⟨⟨j1 x', mem_range_self _, h2⟩, mem_range_self _⟩
      · have h1 := key.2.2
        rw [hH1A y hy] at h1
        have hfy : f y ∉ Z0 := key.1 ▸ hfx
        set x' : N1 := ⟨y, hy, hfy⟩ with hx'
        set y' : N2 := ⟨x, hx, hfx⟩ with hy'
        have h2 : F'.slice 1 (j1 x') = j2 y' :=
          Subtype.ext ((hFsl 1 (j1 x')).symm.trans (h1.trans key.1.symm))
        exact eq_empty_iff_forall_notMem.mp hdisj12 (j2 y')
          ⟨⟨j1 x', mem_range_self _, h2⟩, mem_range_self _⟩
    · rintro ⟨⟨hxy, h⟩, hr⟩
      change x ≠ y at hxy
      change f x = f y at h
      refine ⟨hxy, ?_⟩
      change H 1 x = H 1 y
      have one : ∀ x y : M, x ∈ Aset → x ≠ y → f x = f y →
          (x, y) ∉ ({(γ 0, γ' 1), (γ' 1, γ 0), (γ 1, γ' 0), (γ' 0, γ 1)} : Set (M × M)) →
          H 1 x = H 1 y := by
        intro x y hx hxy h hr
        have hyA : y ∉ Aset := fun hy =>
          hxy (hAinj (subset_closure hx) (subset_closure hy) h)
        have hyB : y ∉ Bset := fun hy => hr (hABpair x y hx hy h)
        have hfy : f y ∈ Z0 := ⟨y, fun h' => h'.elim hyA hyB, rfl⟩
        have hfx : f x ∈ Z0 := h ▸ hfy
        rw [hH1A x hx, hF1Z _ hfx, hHnot 1 y hyA]
        exact h
      by_cases hx : x ∈ Aset
      · exact one x y hx hxy h hr
      by_cases hy : y ∈ Aset
      · exact (one y x hy hxy.symm h.symm fun h' => hr (hswap _ _ h')).symm
      rw [hHnot 1 x hx, hHnot 1 y hy]
      exact h
  have hHloc : ∀ x y : M, (x, y) ∈ doublePoints (H 1) → H 1 =ᶠ[𝓝 x] f := by
    intro x y hxy
    have h1 : H 1 x = f x := by
      have hne : x ≠ y := hxy.1
      have h : H 1 x = H 1 y := hxy.2
      by_cases hx : x ∈ Aset
      · exact (hmixed x y hx (hxA x y hx hne h) h).1
      · exact hHnot 1 x hx
    by_cases hx : x ∈ Aset
    · have hfx : f x ∉ F.support := by
        intro hs
        have hmem : (x, y) ∈ doublePoints f \
            {(γ 0, γ' 1), (γ' 1, γ 0), (γ 1, γ' 0), (γ' 0, γ 1)} := hdp ▸ hxy
        have hyA : y ∉ Aset := fun hy =>
          hmem.1.1 (hAinj (subset_closure hx) (subset_closure hy) hmem.1.2)
        have hyB : y ∉ Bset := fun hy => hmem.2 (hABpair x y hx hy hmem.1.2)
        exact hFZ hs ⟨y, fun h' => h'.elim hyA hyB, hmem.1.2.symm⟩
      have h3 : ∀ᶠ z in 𝓝 x, f z ∉ F.support :=
        hfc.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hfx)
      filter_upwards [h3] with z hz
      exact hHout 1 z fun h => hz h.2
    · have hxC : x ∉ C := fun h => hx (hCA h)
      filter_upwards [hCc.isOpen_compl.mem_nhds (show x ∈ Cᶜ from hxC)] with z hz
      exact hHout 1 z hz
  refine ⟨H, hHs, hHd, hH0,
    { contMDiff := ?_, injective_mfderiv := hHd 1, transverse := fun x y hne h => ?_,
      isInteriorPoint := fun _ => BoundarylessManifold.isInteriorPoint,
      eq_or_eq_of_apply_eq := fun x y z h1 h2 => ?_ }, hdp⟩
  · have h1 : ContMDiff 𝓘(ℝ, EM) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM)) ∞ fun x : M => ((1 : ℝ), x) :=
      contMDiff_const.prodMk contMDiff_id
    exact hHs.comp h1
  swap
  · by_cases hxy : x = y
    · exact Or.inl hxy
    by_cases hyz : y = z
    · exact Or.inr (Or.inl hyz)
    have m1 : (x, y) ∈ doublePoints f \
        {(γ 0, γ' 1), (γ' 1, γ 0), (γ 1, γ' 0), (γ' 0, γ 1)} :=
      hdp ▸ (show (x, y) ∈ doublePoints (H 1) from ⟨hxy, h1⟩)
    have m2 : (y, z) ∈ doublePoints f \
        {(γ 0, γ' 1), (γ' 1, γ 0), (γ 1, γ' 0), (γ' 0, γ 1)} :=
      hdp ▸ (show (y, z) ∈ doublePoints (H 1) from ⟨hyz, h2⟩)
    exact htriple x y z m1.1.2 m2.1.2
  have hxy : (x, y) ∈ doublePoints (H 1) := ⟨hne, h⟩
  have hyx : (y, x) ∈ doublePoints (H 1) := ⟨hne.symm, h.symm⟩
  have hmem : (x, y) ∈ doublePoints f \
      {(γ 0, γ' 1), (γ' 1, γ 0), (γ 1, γ' 0), (γ' 0, γ 1)} := hdp ▸ hxy
  have h7 : crossingDerivative EM EM 𝓘(ℝ, EV) (H 1) (H 1) x y =
      crossingDerivative EM EM 𝓘(ℝ, EV) f f x y := by
    unfold crossingDerivative
    rw [(hHloc x y hxy).mfderiv_eq, (hHloc y x hyx).mfderiv_eq]
    have e1 := (hHloc x y hxy).self_of_nhds
    have e2 := (hHloc y x hyx).self_of_nhds
    rw [e1, e2]
    rfl
  rw [h7]
  exact hf.transverse x y hmem.1.1 hmem.1.2

end SelfIntersections

end Novikov.SmoothCobordism.Whitney
