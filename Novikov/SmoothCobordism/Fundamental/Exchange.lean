module

public import Novikov.SmoothCobordism.HandleHomology.Level
public import Novikov.SmoothCobordism.HandleHomology.Main
public import Novikov.Fibering.Exchange.Level
public import Novikov.Fibering.Exchange.Shift
public import Novikov.Fibering.ChapterVI.Exchange
public import Novikov.Fibering.ChapterII.TwoConnected

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.Fibering.ChapterVI Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.Fibering.ClosedExcision

theorem quasiIso_embeddingPair {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    (ι : C(Z, X)) (hι : IsEmbedding ι) {U V : Set X} (hV : range ι = V) {W : Set Z}
    (hW : W = ι ⁻¹' U) :
    ∃ e : ChainMap (Relative.complex ℤ W) (pairComplex U V),
      e.QuasiIso ∧ ∀ (n : ℕ) (x : Chains ℤ Z n),
        e.f n (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk ⟨push ℤ ι n x,
            push_supportedIn ℤ ι (A := univ) (fun y _ => hV ▸ mem_range_self y) n
              (mem_supportedIn_univ x)⟩ := by
  subst hW
  have hval (n : ℕ) (x : Chains ℤ Z n) : push ℤ ι n x ∈ supportedIn ℤ V n :=
    push_supportedIn ℤ ι (A := univ) (fun y _ => hV ▸ mem_range_self y) n
      (mem_supportedIn_univ x)
  have hmem (n : ℕ) (x : Chains ℤ Z n) :
      push ℤ ι n x ∈ supportedIn ℤ U n ↔ x ∈ supportedIn ℤ (ι ⁻¹' U) n := by
    refine ⟨fun hx => supportedIn_preimage ℤ ι hι _ hx,
      fun hx => push_supportedIn ℤ ι (fun y hy => hy) n hx⟩
  let F (n : ℕ) : Chains ℤ Z n →ₗ[ℤ] (supportedComplex ℤ V).complex.M n :=
    (push ℤ ι n).codRestrict (supportedIn ℤ V n) (hval n)
  let e : ChainMap (Relative.complex ℤ (ι ⁻¹' U)) (pairComplex U V) :=
    { f := fun n => Submodule.mapQ (supportedIn ℤ (ι ⁻¹' U) n) ((pairSub U V).chains n) (F n)
        fun x hx => (hmem n x).2 hx
      comm := fun n x => by
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact congrArg Submodule.Quotient.mk (Subtype.ext (push_boundary ℤ ι n c)) }
  refine ⟨e, ChainMap.quasiIso_of_bijective e fun n => ⟨?_, ?_⟩, fun n x => rfl⟩
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have h1 : F n c ∈ (pairSub U V).chains n := (Submodule.Quotient.mk_eq_zero _).1 hz
    exact (Submodule.Quotient.mk_eq_zero _).2 ((hmem n c).1 h1)
  · intro z
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hc : c.1 ∈ (supportedIn ℤ (univ : Set Z) n).map (push ℤ ι n) := by
      rw [map_supportedIn ℤ ι (n := n) hι.isInducing, image_univ, hV]
      exact c.2
    obtain ⟨d, -, hd⟩ := hc
    exact ⟨Submodule.Quotient.mk d, congrArg Submodule.Quotient.mk (Subtype.ext hd)⟩

end Novikov.Fibering.ClosedExcision

theorem bijective_fundamentalGroup_of_cover {E X N : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace N] [SimplyConnectedSpace E] (p : C(E, X))
    (hp : IsCoveringMap p) (ι : C(N, X)) (hι : IsEmbedding ι) [SimplyConnectedSpace (p ⁻¹' range ι)]
    (hs : ∀ v, ∃ e, p e = ι v) (v : N) : Bijective (FundamentalGroup.map ι v) := by
  set h := hι.toHomeomorph with hh
  set F : Set E := p ⁻¹' range ι with hF
  let q : C(F, N) := ⟨fun x => h.symm ⟨p x.1, x.2⟩,
    h.symm.continuous.comp ((p.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hq (x : F) : ι (q x) = p x.1 := congrArg Subtype.val (h.apply_symm_apply ⟨p x.1, x.2⟩)
  obtain ⟨e, he⟩ := hs v
  have heF : e ∈ F := ⟨v, he.symm⟩
  have hqe : q ⟨e, heF⟩ = v := hι.injective ((hq _).trans he)
  refine ⟨(injective_iff_map_eq_one _).2 fun a ha => ?_, fun a => ?_⟩
  · obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
    have hnull : (ℓ.map ι.continuous).Homotopic (Path.refl (ι v)) := by
      refine Path.Homotopic.Quotient.exact ?_
      have h1 := congrArg FundamentalGroup.toPath ha
      rw [← show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) = a from
        congrArg FundamentalGroup.fromPath hℓ] at h1
      exact h1
    set γ : C(unitInterval, X) := (ℓ.map ι.continuous).toContinuousMap with hγ
    have γ0 : γ 0 = p e := (ℓ.map ι.continuous).source.trans he.symm
    set L := hp.liftPath γ e γ0 with hL
    have hLγ (t) : p (L t) = γ t := congrFun (hp.liftPath_lifts γ e γ0) t
    have hL0 : L 0 = e := hp.liftPath_zero γ e γ0
    have hL1 : L 1 = e := by
      have c0 : (Path.refl (ι v)).toContinuousMap 0 = p e := he.symm
      have h1 := hp.liftPath_apply_one_eq_of_homotopicRel (γ₀ := γ)
        (γ₁ := (Path.refl (ι v)).toContinuousMap) hnull e γ0 c0
      have h2 : ContinuousMap.const unitInterval e =
          hp.liftPath (Path.refl (ι v)).toContinuousMap e c0 := by
        rw [hp.eq_liftPath_iff']
        exact ⟨funext fun _ => he, rfl⟩
      rw [← h2] at h1
      exact h1
    have hLF (t) : L t ∈ F := ⟨ℓ t, (hLγ t).symm⟩
    let L' : Path (⟨e, heF⟩ : F) ⟨e, heF⟩ :=
      { toFun := fun t => ⟨L t, hLF t⟩
        continuous_toFun := L.continuous.subtype_mk _
        source' := Subtype.ext hL0
        target' := Subtype.ext hL1 }
    have h1 := (SimplyConnectedSpace.paths_homotopic L' (Path.refl _)).map q
    have h2 : ℓ = (L'.map q.continuous).cast hqe.symm hqe.symm := by
      ext t
      exact hι.injective ((hLγ t).symm.trans (hq ⟨L t, hLF t⟩).symm)
    have h3 : ℓ.Homotopic (Path.refl v) := by
      have h4 : ((Path.refl (⟨e, heF⟩ : F)).map q.continuous).cast hqe.symm hqe.symm =
          Path.refl v := by
        ext t
        exact hqe
      rw [h2, ← h4]
      exact h1.pathCast _ _
    rw [show a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) from
      (congrArg FundamentalGroup.fromPath hℓ).symm]
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h3)
  · obtain ⟨m, hm⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
    set γ : C(unitInterval, X) := m.toContinuousMap with hγ
    have γ0 : γ 0 = p e := m.source.trans he.symm
    set L := hp.liftPath γ e γ0 with hL
    have hLγ (t) : p (L t) = γ t := congrFun (hp.liftPath_lifts γ e γ0) t
    have hL0 : L 0 = e := hp.liftPath_zero γ e γ0
    have heF' : L 1 ∈ F := ⟨v, (m.target.symm.trans (hLγ 1).symm)⟩
    have hqe' : q ⟨L 1, heF'⟩ = v :=
      hι.injective ((hq _).trans ((hLγ 1).trans m.target))
    have : PathConnectedSpace F := inferInstance
    set τ₀ : Path (⟨e, heF⟩ : F) ⟨L 1, heF'⟩ := PathConnectedSpace.somePath _ _
    let L' : Path e (L 1) := ⟨L, hL0, rfl⟩
    have h1 := (SimplyConnectedSpace.paths_homotopic (τ₀.map continuous_subtype_val) L').map p
    set ℓ : Path v v := (τ₀.map q.continuous).cast hqe.symm hqe'.symm with hℓ
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ), ?_⟩
    have h2 : (ℓ.map ι.continuous).Homotopic m := by
      have e1 : ℓ.map ι.continuous =
          ((τ₀.map continuous_subtype_val).map p.continuous).cast he.symm
            (m.target.symm.trans (hLγ 1).symm) := by
        ext t
        exact hq (τ₀ t)
      have e2 : m = (L'.map p.continuous).cast he.symm (m.target.symm.trans (hLγ 1).symm) := by
        ext t
        exact (hLγ t).symm
      rw [e1]
      conv_rhs => rw [e2]
      exact h1.pathCast _ _
    rw [show a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m) from
      (congrArg FundamentalGroup.fromPath hm).symm]
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h2)

namespace Novikov.Fibering.Splitting

variable {k : ℕ} {M : CompactManifold.{0} (manifoldModel (k + 2))} {f : C(M, Circle)}
  {B : CompactManifold.{0} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {C : CircleCover f} (S : Splitting β C)

theorem exists_retraction_below_slab
    (hbs : ∀ b, Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (S.map ∘ β) b)) :
    Nonempty (Retraction (C := C) S.below (ChapterVI.slab S)) := by
  obtain ⟨Φ, hΦN⟩ := exists_fibreFlow S S.regularAtOne hbs
  obtain ⟨δ, hδ, hδ1, hwidth⟩ := exists_flow_width S Φ hΦN
  obtain ⟨F, hF, hF0, hproj⟩ := exists_liftedFlow S Φ
  have hpi := Real.pi_gt_three
  set O : Set C.total := {x | S.height x < δ} with hO
  set D : Set C.total := O ∩ (S.below ∪ ChapterVI.slab S) with hD
  set τ : unitInterval × D → ℝ := fun z => -(1 - (z.1 : ℝ)) * max (S.height z.2.1) 0 with hτ
  have hτc : Continuous τ :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).neg.mul
      ((S.height.continuous.comp (continuous_subtype_val.comp continuous_snd)).max
        continuous_const)
  have hheight (t : unitInterval) (x : D) :
      S.height (F (τ (t, x), x.1)) = S.height x.1 - (1 - (t : ℝ)) * max (S.height x.1) 0 := by
    rcases le_or_gt (S.height x.1) 0 with h | h
    · have e : τ (t, x) = 0 := by
        change -(1 - (t : ℝ)) * max (S.height x.1) 0 = 0
        rw [max_eq_right h, mul_zero]
      rw [e, hF0, max_eq_right h, mul_zero, sub_zero]
    · have hxO : S.height x.1 < δ := x.2.1
      have hx : |S.height x.1 - ((0 : ℤ) : ℝ) * (2 * Real.pi)| < δ := by
        rw [Int.cast_zero, zero_mul, sub_zero, abs_of_pos h]
        exact hxO
      have ht : |τ (t, x)| ≤ 2 * δ := by
        change |-(1 - (t : ℝ)) * max (S.height x.1) 0| ≤ 2 * δ
        rw [max_eq_left h.le, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 t.2.2),
          abs_of_pos h]
        have := mul_le_of_le_one_left h.le (show 1 - (t : ℝ) ≤ 1 by linarith [t.2.1])
        linarith
      rw [height_retraction S Φ hF hF0 hproj hδ1 hwidth (n := 0) hx ht]
      change S.height x.1 + -(1 - (t : ℝ)) * max (S.height x.1) 0 = _
      ring
  have hval (t : unitInterval) (x : D) (h : 0 < S.height x.1) :
      S.height (F (τ (t, x), x.1)) = t * S.height x.1 := by
    rw [hheight, max_eq_left h.le]
    ring
  have hfix (t : unitInterval) (x : D) (h : S.height x.1 ≤ 0) : F (τ (t, x), x.1) = x.1 := by
    have e : τ (t, x) = 0 := by
      change -(1 - (t : ℝ)) * max (S.height x.1) 0 = 0
      rw [max_eq_right h, mul_zero]
    rw [e, hF0]
  have hslab (t : unitInterval) (x : D) (h : 0 < S.height x.1) :
      F (τ (t, x), x.1) ∈ ChapterVI.slab S ∧ S.height (F (τ (t, x), x.1)) < δ := by
    have hxO : S.height x.1 < δ := x.2.1
    have h0 := mul_nonneg t.2.1 h.le
    have h1 := mul_le_of_le_one_left h.le t.2.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hval t x h]
      exact h0
    · rw [hval t x h]
      linarith
    · rw [hval t x h]
      exact h1.trans_lt hxO
  refine ⟨{
    nbhd := O
    isOpen := isOpen_lt S.height.continuous continuous_const
    subset := fun x (hx : S.height x ≤ 0) => lt_of_le_of_lt hx hδ
    map := ⟨fun z => F (τ z, z.2.1),
      hF.comp (hτc.prodMk (continuous_subtype_val.comp continuous_snd))⟩
    one := fun x => ?_
    zero := fun x => ?_
    mem := fun t x => ?_
    fix := fun t x hx => hfix t x hx
    preserve := fun t x hx => ?_ }⟩
  · change F (-(1 - ((1 : unitInterval) : ℝ)) * max (S.height x.1) 0, x.1) = x.1
    rw [Set.Icc.coe_one, sub_self, neg_zero, zero_mul, hF0]
  · change S.height (F (τ (0, x), x.1)) ≤ 0
    rcases le_or_gt (S.height x.1) 0 with h | h
    · rw [hfix 0 x h]
      exact h
    · rw [hval 0 x h, Set.Icc.coe_zero, zero_mul]
  · change F (τ (t, x), x.1) ∈ O ∩ (S.below ∪ ChapterVI.slab S)
    rcases le_or_gt (S.height x.1) 0 with h | h
    · rw [hfix t x h]
      exact x.2
    · exact ⟨(hslab t x h).2, Or.inr (hslab t x h).1⟩
  · change F (τ (t, x), x.1) ∈ ChapterVI.slab S
    rcases le_or_gt (S.height x.1) 0 with h | h
    · rw [hfix t x h]
      exact hx
    · exact (hslab t x h).1

theorem bijective_pairInc_fibre_slab
    (hbs : ∀ b, Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (S.map ∘ β) b)) (n : ℕ) :
    Bijective (C.pairInc S.invariant_fibre S.invariant_slab S.invariant_below S.invariant_belowT
      (fun _ h => le_of_eq h) (fun _ h => h.2) n) := by
  have hpi := Real.pi_pos
  obtain ⟨ret⟩ := S.exists_retraction_below_slab hbs
  refine bijective_pairInc_of_quasiIso (ClosedExcision.quasiIso_pairMap_of_retract
    S.isClosed_below ret.isOpen ret.subset ret.map ret.one ret.zero ret.mem ret.fix
    ret.preserve) ?_ rfl ?_ _ _ _ _ _ _ n
  · exact Subset.antisymm (fun x hx => le_antisymm hx.1 hx.2.1)
      fun x hx => ⟨le_of_eq hx, S.fibre_subset_slab hx⟩
  · refine Subset.antisymm (union_subset (fun x hx => le_trans (show S.height x ≤ 0 from hx)
      (by positivity)) fun x hx => hx.2) fun x (hx : S.height x ≤ 2 * Real.pi) => ?_
    rcases le_or_gt (S.height x) 0 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.le, hx⟩

theorem subsingleton_H_belowT {i : ℕ} [Subsingleton (C.H S.below S.invariant_below i)] :
    Subsingleton (C.H S.belowT S.invariant_belowT i) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  have h₁ := S.mapsTo_belowT_below
  have h₂ := S.mapsTo_below_belowT
  have hz : (Relative.inducedMap ℤ S.belowT S.below (translate C.group C.tinv) h₁).homologyMap i z
      = 0 := Subsingleton.elim (α := C.H S.below S.invariant_below i) _ _
  have e : (translate C.group C.t).comp (translate C.group C.tinv) = ContinuousMap.id C.total := by
    refine ContinuousMap.ext fun x => ?_
    change C.t • C.tinv • x = x
    rw [C.tinv_eq, smul_inv_smul]
  have h := DFunLike.congr_fun (HandleHomology.relative_comp (translate C.group C.tinv)
    (translate C.group C.t) h₁ h₂ (h₂.comp h₁) i) z
  rw [CircleCover.relative_inducedMap_id S.belowT
      ((translate C.group C.t).comp (translate C.group C.tinv)) (h₂.comp h₁) e i] at h
  exact h.trans ((congrArg _ hz).trans (map_zero _))

theorem subsingleton_PH_below_belowT {r i : ℕ} (hS : S.IsConnected r) (hi : i + 1 ≤ r) :
    Subsingleton (C.PH S.below S.belowT S.invariant_below S.invariant_belowT i) := by
  have hsub : S.below ⊆ S.belowT := S.below_subset_belowT
  have : Subsingleton (C.H S.below S.invariant_below i) := hS.vanishing i (by omega)
  have : Subsingleton (C.H S.below S.invariant_below (i + 1)) := hS.vanishing (i + 1) hi
  have h₁ : Subsingleton (C.H S.belowT S.invariant_belowT (i + 1)) := S.subsingleton_H_belowT
  refine subsingleton_of_forall_eq 0 fun z => ?_
  have hz : (tripleIncl S.below S.belowT).homologyMap i z = 0 :=
    Subsingleton.elim (α := C.H S.below S.invariant_below i) _ _
  obtain ⟨w, hw⟩ := ((tripleShortExact hsub).exact_left i z).1 hz
  rw [← hw]
  have hw0 : w = 0 := Subsingleton.elim (α := C.H S.belowT S.invariant_belowT (i + 1)) _ _
  rw [hw0]
  exact map_zero _

theorem subsingleton_PH_fibre_slab
    (hbs : ∀ b, Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (S.map ∘ β) b))
    {r i : ℕ} (hS : S.IsConnected r) (hi : i + 1 ≤ r) :
    Subsingleton (C.PH S.fibre (ChapterVI.slab S) S.invariant_fibre S.invariant_slab i) := by
  have := S.subsingleton_PH_below_belowT hS hi
  exact (S.bijective_pairInc_fibre_slab hbs i).injective.subsingleton

theorem simplyConnectedSpace_slabSet
    (hbs : ∀ b, Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (S.map ∘ β) b))
    [SimplyConnectedSpace S.fibre] : SimplyConnectedSpace (ChapterVI.slab S) := by
  obtain ⟨Φ, hΦN⟩ := exists_fibreFlow S S.regularAtOne hbs
  obtain ⟨δ, hδ, hδ1, hwidth⟩ := exists_flow_width S Φ hΦN
  obtain ⟨F, hF, hF0, hproj⟩ := exists_liftedFlow S Φ
  exact simplyConnectedSpace_slab S Φ hF hF0 hproj hδ hδ1 hwidth

def slabProj : C(ChapterVI.slab S, Cut S.map) := ⟨slabMap S, continuous_slabMap S⟩

theorem slabProj_smul (g : C.G) (x : ChapterVI.slab S) : slabProj S (g • x) = slabProj S x :=
  (slabMap_eq_iff S _ _).2 ⟨g, rfl⟩

def slabEmbedding (Y : Set (Cut S.map)) : C(slabProj S ⁻¹' Y, C.total) :=
  ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩

theorem isEmbedding_slabEmbedding (Y : Set (Cut S.map)) : IsEmbedding (slabEmbedding S Y) :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

theorem exists_pairComparison {A Y : Set (Cut S.map)} {U V : Set C.total}
    (hA : HandleHomology.sublevelPair (slabProj S) A Y = slabEmbedding S Y ⁻¹' U)
    (hY : range (slabEmbedding S Y) = V) :
    ∃ e : ChainMap (Relative.complex ℤ (HandleHomology.sublevelPair (slabProj S) A Y))
        (pairComplex U V),
      e.QuasiIso ∧ ∀ (n : ℕ) (x : Chains ℤ (slabProj S ⁻¹' Y) n),
        e.f n (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk ⟨push ℤ (slabEmbedding S Y) n x,
            push_supportedIn ℤ (slabEmbedding S Y) (A := univ)
              (fun y _ => hY ▸ mem_range_self y) n (mem_supportedIn_univ x)⟩ :=
  ClosedExcision.quasiIso_embeddingPair _ (isEmbedding_slabEmbedding S Y) hY hA

theorem exists_generator_of_handleBasis {A Y : Set (Cut S.map)} {U V : Set C.total}
    (hU : C.Invariant U) (hV : C.Invariant V)
    (hA : HandleHomology.sublevelPair (slabProj S) A Y = slabEmbedding S Y ⁻¹' U)
    (hY : range (slabEmbedding S Y) = V) {l : ℕ}
    (β : PUnit → Relative.Homology ℤ (HandleHomology.sublevelPair (slabProj S) A Y) l)
    (hβ : Bijective (HandleHomology.orbitSum (slabProj S) (slabProj_smul S) A Y l β)) :
    ∃ e : ChainMap (Relative.complex ℤ (HandleHomology.sublevelPair (slabProj S) A Y))
        (pairComplex U V),
      (∀ (n : ℕ) (x : Chains ℤ (slabProj S ⁻¹' Y) n),
        e.f n (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk ⟨push ℤ (slabEmbedding S Y) n x,
            push_supportedIn ℤ (slabEmbedding S Y) (A := univ)
              (fun y _ => hY ▸ mem_range_self y) n (mem_supportedIn_univ x)⟩) ∧
      Bijective (fun a : C.Ring =>
        a • (show C.PH U V hU hV l from e.homologyMap l (β PUnit.unit))) := by
  obtain ⟨e, he, hf⟩ := exists_pairComparison S hA hY
  refine ⟨e, hf, ?_⟩
  set ε := e.homologyMap l with hε
  have hequiv (g : C.G) : (pairMap (translate C.group (g : C.group)) (hU.mapsTo g)
        (hV.mapsTo g)).comp e =
      e.comp (Relative.inducedMap ℤ _ _
        (HandleHomology.coverTranslate (slabProj S) (slabProj_smul S) Y g)
        (HandleHomology.mapsTo_coverTranslate (slabProj S) (slabProj_smul S) A Y g)) := by
    apply ChainMap.ext
    funext n
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    have h₁ : (pairMap (translate C.group (g : C.group)) (hU.mapsTo g) (hV.mapsTo g)).f n
          (e.f n (Submodule.Quotient.mk x)) =
        e.f n (Submodule.Quotient.mk (push ℤ
          (HandleHomology.coverTranslate (slabProj S) (slabProj_smul S) Y g) n x)) := by
      refine (congrArg _ (hf n x)).trans (Eq.trans ?_ (hf n _).symm)
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      exact (push_comp ℤ (slabEmbedding S Y) (translate C.group (g : C.group)) n x).trans
        (push_comp ℤ (HandleHomology.coverTranslate (slabProj S) (slabProj_smul S) Y g)
          (slabEmbedding S Y) n x).symm
    exact h₁
  let ε' : Relative.Homology ℤ (HandleHomology.sublevelPair (slabProj S) A Y) l →+
      C.PH U V hU hV l := ε.toAddMonoidHom
  change Bijective (fun a : C.Ring => a • ε' (β PUnit.unit))
  have hsmul (a : C.Ring) : a • ε' (β PUnit.unit) =
      ε' (HandleHomology.orbitSum (slabProj S) (slabProj_smul S) A Y l β
        (Finsupp.domLCongr (R := ℤ) (Equiv.prodPUnit C.G).symm a.coeff)) := by
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      rw [zero_smul, MonoidAlgebra.coeff_zero, map_zero, map_zero]
      exact (map_zero ε').symm
    | add a b ha hb =>
      rw [add_smul, ha, hb, MonoidAlgebra.coeff_add, map_add, map_add]
      exact (map_add ε' _ _).symm
    | single g m =>
      rw [MonoidAlgebra.coeff_single, Finsupp.domLCongr_single,
        HandleHomology.orbitSum_single, map_zsmul]
      change MonoidAlgebra.lift ℤ _ C.G (C.pairEnd U V hU hV l) (MonoidAlgebra.single g m)
        (ε (β PUnit.unit)) = _
      rw [MonoidAlgebra.lift_single, LinearMap.smul_apply]
      refine congrArg (m • ·) ?_
      have h := congrArg (fun φ => φ.homologyMap l) (hequiv g)
      simp only [ChainMap.homologyMap_comp] at h
      exact LinearMap.congr_fun h (β PUnit.unit)
  have hcoeff : Bijective (fun a : C.Ring => a.coeff) :=
    ⟨fun _ _ h => MonoidAlgebra.coeff_injective h, fun x => ⟨MonoidAlgebra.ofCoeff x, rfl⟩⟩
  rw [funext hsmul]
  exact (he l).comp (hβ.comp ((Finsupp.domLCongr (R := ℤ)
    (Equiv.prodPUnit C.G).symm).bijective.comp hcoeff))

theorem slabProj_preimage_lower :
    slabProj S ⁻¹' range (lower S.regularAtOne) = Subtype.val ⁻¹' S.fibre := by
  ext x
  refine (angleFraction_eq_zero_iff S.regularAtOne (slabProj S x)).symm.trans ?_
  change S.height x.1 / (2 * Real.pi) = 0 ↔ S.height x.1 = 0
  rw [div_eq_zero_iff, or_iff_left (by positivity)]

theorem slabProj_preimage_upper :
    slabProj S ⁻¹' range (upper S.regularAtOne) =
      Subtype.val ⁻¹' {x : C.total | S.height x = 2 * Real.pi} := by
  ext x
  refine (angleFraction_eq_one_iff S.regularAtOne (slabProj S x)).symm.trans ?_
  change S.height x.1 / (2 * Real.pi) = 1 ↔ S.height x.1 = 2 * Real.pi
  rw [div_eq_one_iff_eq (by positivity)]

theorem simplyConnectedSpace_preimage_lower [SimplyConnectedSpace S.fibre] :
    SimplyConnectedSpace (slabProj S ⁻¹' range (lower S.regularAtOne)) := by
  rw [slabProj_preimage_lower]
  have e : (Subtype.val ⁻¹' S.fibre : Set (ChapterVI.slab S)) ≃ₜ S.fibre :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, S.fibre_subset_slab x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace

theorem simplyConnectedSpace_preimage_upper [SimplyConnectedSpace S.fibre] :
    SimplyConnectedSpace (slabProj S ⁻¹' range (upper S.regularAtOne)) := by
  rw [slabProj_preimage_upper]
  have hpi := Real.pi_pos
  have h₁ (x : S.fibre) : S.height (C.t • x.1) = 2 * Real.pi := by
    rw [S.height_t_smul, show S.height x.1 = 0 from x.2, zero_add]
  have h₂ (x : C.total) (hx : S.height x = 2 * Real.pi) : S.height (C.tinv • x) = 0 := by
    rw [S.height_tinv_smul_eq, hx, sub_self]
  have hs (x : S.fibre) : C.t • x.1 ∈ ChapterVI.slab S := by
    refine ⟨?_, (h₁ x).le⟩
    rw [h₁ x]
    positivity
  have e : (Subtype.val ⁻¹' {x : C.total | S.height x = 2 * Real.pi} :
      Set (ChapterVI.slab S)) ≃ₜ S.fibre :=
    { toFun := fun x => ⟨C.tinv • x.1.1, h₂ _ x.2⟩
      invFun := fun x => ⟨⟨C.t • x.1, hs x⟩, h₁ x⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by
        change C.t • C.tinv • x.1.1 = x.1.1
        rw [C.tinv_eq, smul_inv_smul]))
      right_inv := fun x => Subtype.ext (by
        change C.tinv • C.t • x.1 = x.1
        rw [C.tinv_eq, inv_smul_smul])
      continuous_toFun := Continuous.subtype_mk
        ((continuous_const_smul C.tinv).comp
          (continuous_subtype_val.comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
        ((continuous_const_smul C.t).comp continuous_subtype_val) _) _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace

theorem bijective_fundamentalGroup_lower [SimplyConnectedSpace (ChapterVI.slab S)]
    [SimplyConnectedSpace S.fibre]
    (v : (ChapterVI.fibre S.regularAtOne).carrier) :
    Bijective (FundamentalGroup.map (⟨lower S.regularAtOne,
      (lower_isSmoothEmbedding S.regularAtOne).contMDiff.continuous⟩ :
        C((ChapterVI.fibre S.regularAtOne).carrier, Cut S.map)) v) := by
  have := S.simplyConnectedSpace_preimage_lower
  exact bijective_fundamentalGroup_of_cover (slabProj S)
    (isQuotientCoveringMap_slabMap S).isCoveringMap _
    (lower_isSmoothEmbedding S.regularAtOne).isEmbedding (fun _ => surjective_slabMap S _) v

theorem bijective_fundamentalGroup_upper [SimplyConnectedSpace (ChapterVI.slab S)]
    [SimplyConnectedSpace S.fibre]
    (v : (ChapterVI.fibre S.regularAtOne).carrier) :
    Bijective (FundamentalGroup.map (⟨upper S.regularAtOne,
      (upper_isSmoothEmbedding S.regularAtOne).contMDiff.continuous⟩ :
        C((ChapterVI.fibre S.regularAtOne).carrier, Cut S.map)) v) := by
  have := S.simplyConnectedSpace_preimage_upper
  exact bijective_fundamentalGroup_of_cover (slabProj S)
    (isQuotientCoveringMap_slabMap S).isCoveringMap _
    (upper_isSmoothEmbedding S.regularAtOne).isEmbedding (fun _ => surjective_slabMap S _) v

theorem subsingleton_relative_upper [SimplyConnectedSpace (ChapterVI.slab S)]
    [SimplyConnectedSpace S.fibre] {i : ℕ} (hi : i ≤ 1) :
    Subsingleton (Relative.Homology ℤ (slabProj S ⁻¹' range (upper S.regularAtOne)) i) := by
  have := S.simplyConnectedSpace_preimage_upper
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
  · have h : PathConnectedSpace (slabProj S ⁻¹' range (upper S.regularAtOne)) := inferInstance
    obtain ⟨x⟩ := h.nonempty
    exact ChapterII.subsingleton_relative_zero ⟨x.1, x.2⟩
  · exact ChapterII.subsingleton_relative_one

end Novikov.Fibering.Splitting
