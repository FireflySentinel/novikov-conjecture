module

public import Novikov.HomotopySphere.EvenSurgery.Orthogonality
public import Novikov.HomotopySphere.EvenSurgery.SphereMaps
public import Novikov.HomotopySphere.EvenSurgery.SphereEmbedding
public import Novikov.SmoothCobordism.Slide.Interior
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (CompactManifold SurgeryTube HandleSphere IsSmoothOpenEmbedding)
open SmoothCobordism.Slide (ManifoldInterior)

universe u

section Local

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {X Y : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]

theorem isLocalDiffeomorphAt_congr {f g : X → Y} {x : X} (h : IsLocalDiffeomorphAt I J ∞ f x)
    (heq : f =ᶠ[𝓝 x] g) : IsLocalDiffeomorphAt I J ∞ g x := by
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 heq
  set Ψ := h.localInverse with hΨ
  have hx : x ∈ Ψ.target := h.localInverse_mem_target
  have key : ∀ y ∈ Ψ.target, Ψ.symm y = f y := fun y hy => by
    have h₁ : Ψ.symm y ∈ Ψ.source := Ψ.symm.map_source hy
    have h₂ : f (Ψ (Ψ.symm y)) = Ψ.symm y := h.localInverse_right_inv h₁
    have h₃ : Ψ (Ψ.symm y) = y := Ψ.right_inv hy
    rw [h₃] at h₂
    exact h₂.symm
  let Φ : PartialDiffeomorph I J X Y ∞ :=
    { toFun := g
      invFun := Ψ
      source := Ψ.target ∩ O
      target := Ψ.source ∩ Ψ ⁻¹' O
      map_source' := fun y hy => by
        have e : Ψ.symm y = g y := (key y hy.1).trans (hO y hy.2)
        rw [← e]
        refine ⟨Ψ.symm.map_source hy.1, ?_⟩
        have e' : Ψ (Ψ.symm y) = y := Ψ.right_inv hy.1
        rw [mem_preimage, e']
        exact hy.2
      map_target' := fun w hw => ⟨Ψ.map_source hw.1, hw.2⟩
      left_inv' := fun y hy => by
        rw [← (key y hy.1).trans (hO y hy.2)]
        exact Ψ.right_inv hy.1
      right_inv' := fun w hw => by
        have e : Ψ.symm (Ψ w) = g (Ψ w) := (key _ (Ψ.map_source hw.1)).trans (hO _ hw.2)
        rw [← e]
        exact Ψ.left_inv hw.1
      open_source := Ψ.open_target.inter hOo
      open_target := Ψ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Ψ.open_source hOo
      contMDiffOn_toFun := (Ψ.symm.contMDiffOn_toFun.mono inter_subset_left).congr fun y hy =>
        ((key y hy.1).trans (hO y hy.2)).symm
      contMDiffOn_invFun := Ψ.contMDiffOn_toFun.mono inter_subset_left }
  exact Φ.isLocalDiffeomorphAt _ _ _ ⟨hx, hxO⟩

theorem isLocalDiffeomorphAt_of_comp_val (U : TopologicalSpace.Opens X) (g : X → Y) (y : U)
    (h : IsLocalDiffeomorphAt I J ∞ (fun x : U => g x.1) y) :
    IsLocalDiffeomorphAt I J ∞ g y.1 := by
  set Ψ := h.localInverse with hΨ
  have hmem : y ∈ Ψ.target := h.localInverse_mem_target
  have key : ∀ z ∈ Ψ.target, g z.1 = Ψ.symm z := fun z hz => by
    have h₁ : Ψ.symm z ∈ Ψ.source := Ψ.symm.map_source hz
    have h₂ : g (Ψ (Ψ.symm z)).1 = Ψ.symm z := h.localInverse_right_inv h₁
    have h₃ : Ψ (Ψ.symm z) = z := Ψ.right_inv hz
    rwa [h₃] at h₂
  let Φ : PartialDiffeomorph I J X Y ∞ :=
    { toFun := g
      invFun := fun w => (Ψ w).1
      source := Subtype.val '' Ψ.target
      target := Ψ.source
      map_source' := by
        rintro _ ⟨z, hz, rfl⟩
        rw [key z hz]
        exact Ψ.symm.map_source hz
      map_target' := fun w hw => mem_image_of_mem _ (Ψ.map_source hw)
      left_inv' := by
        rintro _ ⟨z, hz, rfl⟩
        rw [show (Ψ (g z.1)).1 = (Ψ (Ψ.symm z)).1 from by rw [key z hz]]
        exact congrArg Subtype.val (Ψ.right_inv hz)
      right_inv' := fun w hw => h.localInverse_right_inv hw
      open_source := U.isOpen.isOpenMap_subtype_val _ Ψ.open_target
      open_target := Ψ.open_source
      contMDiffOn_toFun := by
        rintro _ ⟨z, hz, rfl⟩
        refine (contMDiffAt_subtype_iff.1 ?_).contMDiffWithinAt
        refine (Ψ.symm.contMDiffOn_toFun.contMDiffAt
          (Ψ.open_target.mem_nhds hz)).congr_of_eventuallyEq ?_
        filter_upwards [Ψ.open_target.mem_nhds hz] with w hw
        exact key w hw
      contMDiffOn_invFun := contMDiff_subtype_val.comp_contMDiffOn Ψ.contMDiffOn_toFun }
  exact Φ.isLocalDiffeomorphAt _ _ _ (mem_image_of_mem _ hmem)

end Local

def ballDiffeomorph (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    PartialDiffeomorph (𝓡 m) (𝓡 m) (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ∞ where
  toFun v := ε • OpenPartialHomeomorph.univUnitBall v
  invFun w := OpenPartialHomeomorph.univUnitBall.symm (ε⁻¹ • w)
  source := univ
  target := ball 0 ε
  map_source' v _ := by
    have h : OpenPartialHomeomorph.univUnitBall v ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1 :=
      OpenPartialHomeomorph.univUnitBall.map_source (mem_univ v)
    rw [mem_ball_zero_iff] at h ⊢
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact (mul_lt_mul_of_pos_left h hε).trans_eq (mul_one ε)
  map_target' _ _ := mem_univ _
  left_inv' v _ := by
    rw [inv_smul_smul₀ hε.ne']
    exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ v)
  right_inv' w hw := by
    have h : ε⁻¹ • w ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε,
        mul_one]
      exact mem_ball_zero_iff.1 hw
    have h' : OpenPartialHomeomorph.univUnitBall (OpenPartialHomeomorph.univUnitBall.symm
        (ε⁻¹ • w)) = ε⁻¹ • w := OpenPartialHomeomorph.univUnitBall.right_inv h
    change ε • OpenPartialHomeomorph.univUnitBall _ = w
    rw [h', smul_inv_smul₀ hε.ne']
  open_source := isOpen_univ
  open_target := isOpen_ball
  contMDiffOn_toFun := by
    have h : ContDiff ℝ ∞
        (OpenPartialHomeomorph.univUnitBall : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :=
      OpenPartialHomeomorph.contDiff_univUnitBall
    exact (h.const_smul ε).contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    have h : ContDiffOn ℝ ∞ (OpenPartialHomeomorph.univUnitBall.symm :
        EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (ball 0 1) :=
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
    have hs : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin m) => ε⁻¹ • w :=
      contDiff_id.const_smul ε⁻¹
    refine (h.comp hs.contDiffOn fun w hw => ?_).contMDiffOn
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε,
      mul_one]
    exact mem_ball_zero_iff.1 hw

theorem exists_shrunk_tube {d q m : ℕ} {V : CompactManifold.{u} (manifoldModel d)}
    (T : SurgeryTube V q m) (O : Set V) (hO : IsOpen O) (hc : ∀ s, T.toFun (s, 0) ∈ O) :
    ∃ T' : SurgeryTube V q m, (∀ s, T'.toFun (s, 0) = T.toFun (s, 0)) ∧ range T'.toFun ⊆ O := by
  have hcont := T.isSmoothOpenEmbedding.isOpenEmbedding.continuous
  obtain ⟨a, b, -, hb, ha, h0, hab⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set (HandleSphere q)))
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin (m + 1))))) (hO.preimage hcont)
    (by
      rintro ⟨s, v⟩ ⟨-, hv⟩
      rw [mem_singleton_iff] at hv
      subst hv
      exact hc s)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hb 0 (h0 rfl)
  set ρ := ballDiffeomorph (m + 1) hε with hρ
  have hρ0 : ρ 0 = 0 := by
    change ε • OpenPartialHomeomorph.univUnitBall (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0
    rw [OpenPartialHomeomorph.univUnitBall_apply_zero, smul_zero]
  let Φ : PartialDiffeomorph ((𝓡 (q - 1)).prod (𝓡 (m + 1))) ((𝓡 (q - 1)).prod (𝓡 (m + 1)))
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) ∞ :=
    { toFun := Prod.map id ρ
      invFun := Prod.map id ρ.symm
      source := univ
      target := univ ×ˢ ball 0 ε
      map_source' := fun p _ => ⟨mem_univ _, ρ.map_source (mem_univ p.2)⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => Prod.ext rfl (ρ.left_inv (mem_univ p.2))
      right_inv' := fun p hp => Prod.ext rfl (ρ.right_inv hp.2)
      open_source := isOpen_univ
      open_target := isOpen_univ.prod isOpen_ball
      contMDiffOn_toFun := contMDiffOn_fst.prodMk
        (ρ.contMDiffOn_toFun.comp contMDiffOn_snd fun _ _ => mem_univ _)
      contMDiffOn_invFun := contMDiffOn_fst.prodMk
        (ρ.contMDiffOn_invFun.comp contMDiffOn_snd fun _ h => h.2) }
  have hld : IsLocalDiffeomorph ((𝓡 (q - 1)).prod (𝓡 (m + 1))) (manifoldModel d) ∞
      (T.toFun ∘ Prod.map id ρ) := fun p =>
    (Φ.isLocalDiffeomorphAt _ _ _ (mem_univ p)).comp (manifoldModel d) _
      (T.isSmoothOpenEmbedding.isLocalDiffeomorph _)
  have hρinj : Injective ρ := fun v w h => by
    have := congrArg ρ.symm h
    rwa [show ρ.symm (ρ v) = v from ρ.left_inv (mem_univ v),
      show ρ.symm (ρ w) = w from ρ.left_inv (mem_univ w)] at this
  have hinj : Injective (T.toFun ∘ Prod.map id ρ) :=
    T.isSmoothOpenEmbedding.isOpenEmbedding.injective.comp (injective_id.prodMap hρinj)
  have hcont' : Continuous (T.toFun ∘ Prod.map id ρ) := by
    refine hcont.comp (continuous_fst.prodMk ?_)
    exact (ρ.contMDiffOn_toFun.continuousOn.comp_continuous continuous_snd
      fun _ => mem_univ _)
  refine ⟨⟨T.dim_eq, T.toFun ∘ Prod.map id ρ,
    ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hcont' hinj hld.isOpenMap, hld⟩⟩,
    fun s => congrArg T.toFun (Prod.ext rfl hρ0), ?_⟩
  rintro _ ⟨p, rfl⟩
  exact hab ⟨ha (mem_univ _), hball (ρ.map_source (mem_univ p.2))⟩

theorem simplyConnectedSpace_compl_of_collar {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] {A : Set X} (C : LefschetzDuality.Collar A) :
    SimplyConnectedSpace (Aᶜ : Set X) := by
  let move (s t : unitInterval) : unitInterval :=
    ⟨t + s * (1 - t) / 2, by
      have hs := s.2
      have ht := t.2
      have h := mul_nonneg hs.1 (sub_nonneg.2 ht.2)
      have h' := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.2 ht.2)
      exact ⟨by linarith [ht.1], by linarith⟩⟩
  have hmove : Continuous fun p : unitInterval × unitInterval => move p.1 p.2 := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_snd).add
      (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd))).div_const 2)
  have hmove0 (t) : move 0 t = t := Subtype.ext (by
    change (t : ℝ) + 0 * (1 - t) / 2 = t
    ring)
  have hmove1 (s) : move s 1 = 1 := Subtype.ext (by
    change (1 : ℝ) + s * (1 - 1) / 2 = 1
    ring)
  have hmem : ∀ p, C.map p ∈ A ↔ p.2 = 0 := C.mem_iff
  classical
  let e := C.closedEmbedding.isEmbedding.toHomeomorph
  let h : unitInterval × X → X := fun z =>
    if hz : z.2 ∈ range C.map then
      C.map ((e.symm ⟨z.2, hz⟩).1, move z.1 (e.symm ⟨z.2, hz⟩).2)
    else z.2
  have hin (s p) : h (s, C.map p) = C.map (p.1, move s p.2) := by
    have hp : e.symm ⟨C.map p, mem_range_self p⟩ = p := e.symm_apply_apply p
    exact (dite_eq_left (mem_range_self p)).trans (by rw [hp])
  have hout (s x) (hx : x ∉ C.map '' {p | (p.2 : ℝ) < 1}) : h (s, x) = x := by
    by_cases hr : x ∈ range C.map
    · obtain ⟨p, rfl⟩ := hr
      have hp : p.2 = 1 := by
        refine Subtype.ext (le_antisymm p.2.2.2 (not_lt.1 fun hlt => hx ⟨p, hlt, rfl⟩))
      rw [hin, hp, hmove1, ← hp]
    · exact dite_eq_right hr
  have hc : Continuous h := by
    have h₁ : ContinuousOn h (univ ×ˢ range C.map) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let q : (univ ×ˢ range C.map : Set (unitInterval × X)) → A × unitInterval := fun z =>
        e.symm ⟨z.1.2, z.2.2⟩
      have hq : Continuous q := e.symm.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      have heq : Set.domRestrict (univ ×ˢ range C.map) h = fun z =>
          C.map ((q z).1, move z.1.1 (q z).2) := funext fun z => dite_eq_left z.2.2
      rw [heq]
      exact C.closedEmbedding.continuous.comp ((continuous_fst.comp hq).prodMk
        (hmove.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snd.comp hq))))
    have h₂ : ContinuousOn h (univ ×ˢ (C.map '' {p | (p.2 : ℝ) < 1})ᶜ) :=
      continuous_snd.continuousOn.congr fun z hz => hout z.1 z.2 hz.2
    have hu : (univ ×ˢ range C.map) ∪ (univ ×ˢ (C.map '' {p | (p.2 : ℝ) < 1})ᶜ) =
        (univ : Set (unitInterval × X)) := by
      refine eq_univ_of_forall fun z => ?_
      by_cases hz : z.2 ∈ range C.map
      · exact Or.inl ⟨mem_univ _, hz⟩
      · exact Or.inr ⟨mem_univ _, fun hm => hz (image_subset_range _ _ hm)⟩
    rw [← continuousOn_univ, ← hu]
    exact h₁.union_of_isClosed h₂ (isClosed_univ.prod C.closedEmbedding.isClosed_range)
      (isClosed_univ.prod C.open_initial.isClosed_compl)
  have h0 (x) : h (0, x) = x := by
    by_cases hr : x ∈ range C.map
    · obtain ⟨p, rfl⟩ := hr
      rw [hin, hmove0]
    · exact dite_eq_right hr
  have houtA (x) (hr : x ∉ range C.map) : x ∉ A := fun hx =>
    hr ⟨(⟨x, hx⟩, 0), C.zero ⟨x, hx⟩⟩
  have hkeep (s x) (hx : x ∉ A) : h (s, x) ∉ A := by
    by_cases hr : x ∈ range C.map
    · obtain ⟨p, rfl⟩ := hr
      rw [hin, hmem]
      intro hz
      have hz' : (p.2 : ℝ) + s * (1 - p.2) / 2 = 0 := congrArg Subtype.val hz
      have h₁ := mul_nonneg s.2.1 (sub_nonneg.2 p.2.2.2)
      have h₂ := p.2.2.1
      exact hx ((hmem p).2 (Subtype.ext (show (p.2 : ℝ) = 0 by linarith)))
    · rwa [show h (s, x) = x from dite_eq_right hr]
  have h1 (x) : h (1, x) ∉ A := by
    by_cases hr : x ∈ range C.map
    · obtain ⟨p, rfl⟩ := hr
      rw [hin, hmem]
      intro hz
      have hz' : (p.2 : ℝ) + 1 * (1 - p.2) / 2 = 0 := congrArg Subtype.val hz
      linarith [p.2.2.1]
    · rw [show h (1, x) = x from dite_eq_right hr]
      exact houtA x hr
  let E : ContinuousMap.HomotopyEquiv (Aᶜ : Set X) X :=
    { toFun := ⟨Subtype.val, continuous_subtype_val⟩
      invFun := ⟨fun x => ⟨h (1, x), h1 x⟩,
        (hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
      left_inv := ⟨{
        toFun := fun z => ⟨h (unitInterval.symm z.1, z.2.1), hkeep _ _ z.2.2⟩
        continuous_toFun := (hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (by
          change h (unitInterval.symm 0, x.1) = h (1, x.1)
          rw [unitInterval.symm_zero])
        map_one_left := fun x => Subtype.ext (by
          change h (unitInterval.symm 1, x.1) = x.1
          rw [unitInterval.symm_one, h0]) }⟩
      right_inv := ⟨{
        toFun := fun z => h (unitInterval.symm z.1, z.2)
        continuous_toFun := hc.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun x => by
          change h (unitInterval.symm 0, x) = h (1, x)
          rw [unitInterval.symm_zero]
        map_one_left := fun x => by
          change h (unitInterval.symm 1, x) = x
          rw [unitInterval.symm_one, h0] }⟩ }
  exact E.simplyConnectedSpace

namespace Filling

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n} (F : Filling k M)

structure IsEmbeddedSphere (f : C(HandleSphere (k + 1), F.total)) : Prop where
  isEmbedding : IsEmbedding f
  contMDiff : ContMDiff (𝓡 (k + 1 - 1)) (manifoldModel (n + 1)) ∞ f
  injective_mfderiv : ∀ s, Injective (mfderiv (𝓡 (k + 1 - 1)) (manifoldModel (n + 1)) f s)
  isInteriorPoint : ∀ s, (manifoldModel (n + 1)).IsInteriorPoint (f s)

def Extends (f : C(HandleSphere (k + 1), F.total)) : Prop :=
  ∃ T : SurgeryTube F.total (k + 1) (k - 1), ∀ s, T.toFun (s, 0) = f s

theorem exists_embeddedSphere_homotopic_in (hk : 3 ≤ k) (h : k + k = n + 1)
    (U : TopologicalSpace.Opens F.total) [SimplyConnectedSpace U]
    (hU : ∀ x ∈ U, (manifoldModel (n + 1)).IsInteriorPoint x)
    (f : C(HandleSphere (k + 1), U)) :
    ∃ g : C(HandleSphere (k + 1), U),
      F.IsEmbeddedSphere ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, F.total)).comp g) ∧
        f.Homotopic g := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 3 := ⟨k - 3, by omega⟩
  let V : TopologicalSpace.Opens (ManifoldInterior (manifoldModel (n + 1)) F.total) :=
    ⟨ManifoldInterior.val ⁻¹' (U : Set F.total), U.isOpen.preimage ManifoldInterior.continuous_val⟩
  let e : V ≃ₜ U :=
    { toFun := fun v => ⟨v.1.val, v.2⟩
      invFun := fun x => ⟨ManifoldInterior.mk x.1 (hU x.1 x.2), x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (ManifoldInterior.continuous_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        have h : Continuous fun x : U =>
            (ManifoldInterior.mk x.1 (hU x.1 x.2) :
              ManifoldInterior (manifoldModel (n + 1)) F.total) :=
          ManifoldInterior.isOpenEmbedding_val.isEmbedding.continuous_iff.2 continuous_subtype_val
        exact h.subtype_mk _ }
  have : SimplyConnectedSpace V := e.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨g, hfg, hg, hinj, himm⟩ := exists_embedding_homotopic (q := q) (EV := Fin (n + 1) → ℝ)
    (V := V) (by rw [Module.finrank_fin_fun]; omega) ((e.symm : C(U, V)).comp f)
  refine ⟨(e : C(V, U)).comp g, ?_, ?_⟩
  swap
  · have h := (ContinuousMap.Homotopic.refl (e : C(V, U))).comp hfg
    have he : (e : C(V, U)).comp ((e.symm : C(U, V)).comp f) = f :=
      ContinuousMap.ext fun s => e.apply_symm_apply (f s)
    rwa [he] at h
  set g₁ : HandleSphere (q + 4) → ManifoldInterior (manifoldModel (n + 1)) F.total :=
    fun s => (g s).1 with hg₁
  have hg₁s : ContMDiff (𝓡 (q + 3)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ g₁ := contMDiff_subtype_val.comp hg
  have hg₂s : ContMDiff (𝓡 (q + 3)) (manifoldModel (n + 1)) ∞
      (ManifoldInterior.val ∘ g₁) := ManifoldInterior.contMDiff_val.comp hg₁s
  refine ⟨?_, hg₂s, fun s => ?_, fun s => (g₁ s).val_mem⟩
  · exact (hg₂s.continuous.isClosedEmbedding (ManifoldInterior.val_injective.comp
      (Subtype.val_injective.comp hinj))).isEmbedding
  · have h₁ : Injective (mfderiv (𝓡 (q + 3)) 𝓘(ℝ, Fin (n + 1) → ℝ) g₁ s) := by
      have hv := SmoothCobordism.Whitney.mfderiv_subtype_val_id (E := Fin (n + 1) → ℝ) V (g s)
      have hc := mfderiv_comp s hv.1 ((hg s).mdifferentiableAt (by simp))
      intro a b hab
      have ha := DFunLike.congr_fun hc a
      have hb := DFunLike.congr_fun hc b
      have hid (w : Fin (n + 1) → ℝ) : (show (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) from
          mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) (Subtype.val :
            V → ManifoldInterior (manifoldModel (n + 1)) F.total) (g s)) w = w :=
        DFunLike.congr_fun hv.2 w
      exact himm s ((hid _).symm.trans (ha.symm.trans (hab.trans (hb.trans (hid _)))))
    have h₂ := ManifoldInterior.mfderiv_eq_val (K := 𝓡 (q + 3)) (I := manifoldModel (n + 1))
      (M := F.total) g₁ s
    change Injective (mfderiv (𝓡 (q + 3)) (manifoldModel (n + 1)) (ManifoldInterior.val ∘ g₁) s)
    intro a b hab
    exact h₁ ((DFunLike.congr_fun h₂ a).trans (hab.trans (DFunLike.congr_fun h₂ b).symm))

theorem exists_embeddedSphere_homotopic (hk : 3 ≤ k) (h : k + k = n + 1)
    (f : C(HandleSphere (k + 1), F.total))
    (hf : ∀ s, (manifoldModel (n + 1)).IsInteriorPoint (f s)) :
    ∃ g, F.IsEmbeddedSphere g ∧ f.Homotopic g := by
  have := F.isConnectedBelow.1
  have : SimplyConnectedSpace F.total :=
    simplyConnectedSpace_of_subsingleton_pi (F.isConnectedBelow.2 1 one_pos (by omega))
  obtain ⟨c, hc, h0, ho⟩ :=
    (LefschetzDuality.isCollaredManifold_range_boundaryParametrization F.boundary).1
  let C : LefschetzDuality.Collar (range F.boundary.toFun) := ⟨c, hc, h0, ho⟩
  let U : TopologicalSpace.Opens F.total := ⟨(range F.boundary)ᶜ,
    (isCompact_range F.boundaryMap.continuous).isClosed.isOpen_compl⟩
  have : SimplyConnectedSpace U := simplyConnectedSpace_compl_of_collar C
  have hU (x) : x ∈ U ↔ (manifoldModel (n + 1)).IsInteriorPoint x := by
    change x ∉ range F.boundary.toFun ↔ _
    rw [F.boundary.range_eq]
    exact (manifoldModel (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint x |>.symm
  obtain ⟨g, hg, hfg⟩ := F.exists_embeddedSphere_homotopic_in hk h U (fun x hx => (hU x).1 hx)
    ⟨fun s => ⟨f s, (hU _).2 (hf s)⟩, f.continuous.subtype_mk _⟩
  refine ⟨_, hg, ?_⟩
  exact (ContinuousMap.Homotopic.refl
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, F.total))).comp hfg

theorem exists_embeddedSphere (hk : 3 ≤ k) (h : k + k = n + 1) (x : F.homology) :
    ∃ f, F.IsEmbeddedSphere f ∧ F.Carries f x := by
  obtain ⟨f, hf, w, hw, hx⟩ := F.exists_interior_sphere hk x
  obtain ⟨g, hg, hfg⟩ := F.exists_embeddedSphere_homotopic hk h f hf
  refine ⟨g, hg, w, hw, ?_⟩
  rw [← Homology.map_eq_of_homotopic ℤ hfg]
  exact hx

theorem represented_of_extends {f : C(HandleSphere (k + 1), F.total)} {x : F.homology}
    (hx : F.Carries f x) (he : F.Extends f) : F.Represented x := by
  obtain ⟨T, hT⟩ := he
  obtain ⟨g, hg, rfl⟩ := hx
  refine ⟨T, g, hg, ?_⟩
  exact congrArg (fun f => Homology.map ℤ f k g) (ContinuousMap.ext hT)

theorem isEmbeddedSphere_comp_openEmbedding
    {M' : OrientedHomotopySphere.{u} n} {F' : Filling k M'} (U : TopologicalSpace.Opens F'.total)
    (hU : (U : Set F'.total) = (manifoldModel (n + 1)).interior F'.total)
    (ι : C(F'.total, F.total))
    (hι : IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1))
      fun x : U => ι x.1) (a : F'.homology) (f : C(HandleSphere (k + 1), F'.total))
    (hf : F'.IsEmbeddedSphere f) (hfa : F'.Carries f a) :
    F.IsEmbeddedSphere (ι.comp f) ∧ F.Carries (ι.comp f) (Homology.map ℤ ι k a) ∧
      (F.Extends (ι.comp f) → F'.Extends f) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hfU : ∀ s, f s ∈ U := fun s => by
    change f s ∈ (U : Set F'.total)
    rw [hU]
    exact hf.isInteriorPoint s
  have hιf : ∀ s, IsLocalDiffeomorphAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ ι (f s) :=
    fun s => isLocalDiffeomorphAt_of_comp_val U ι ⟨f s, hfU s⟩ (hι.isLocalDiffeomorph _)
  have hinjU : InjOn ι U := fun a ha b hb hab =>
    congrArg Subtype.val (hι.isOpenEmbedding.injective
      (show (fun x : U => ι x.1) ⟨a, ha⟩ = (fun x : U => ι x.1) ⟨b, hb⟩ from hab))
  have hsphere : F.IsEmbeddedSphere (ι.comp f) := by
    refine ⟨?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
    · exact hι.isOpenEmbedding.isEmbedding.comp
        (hf.isEmbedding.codRestrict (U : Set F'.total) hfU)
    · exact (hιf s).contMDiffAt.comp s (hf.contMDiff s)
    · have hd : mfderiv (𝓡 (k + 1 - 1)) (manifoldModel (n + 1)) (ι ∘ f) s =
          (mfderiv (manifoldModel (n + 1)) (manifoldModel (n + 1)) ι (f s)).comp
            (mfderiv (𝓡 (k + 1 - 1)) (manifoldModel (n + 1)) f s) :=
        mfderiv_comp s ((hιf s).mdifferentiableAt hne) ((hf.contMDiff s).mdifferentiableAt hne)
      change Injective (mfderiv (𝓡 (k + 1 - 1)) (manifoldModel (n + 1)) (ι ∘ f) s)
      rw [hd]
      exact ((hιf s).mfderivToContinuousLinearEquiv hne).injective.comp (hf.injective_mfderiv s)
    · exact ((hιf s).isInteriorPoint_iff hne).1 (hf.isInteriorPoint s)
  have hcarries : F.Carries (ι.comp f) (Homology.map ℤ ι k a) := by
    obtain ⟨g, hg, rfl⟩ := hfa
    exact ⟨g, hg, LinearMap.congr_fun (Homology.map_comp ℤ f ι k) g⟩
  refine ⟨hsphere, hcarries, fun hext => ?_⟩
  obtain ⟨T, hT⟩ := hext
  have hOo : IsOpen (ι '' U) := by
    rw [image_eq_range]
    exact hι.isOpenEmbedding.isOpen_range
  obtain ⟨T', hT', hrange⟩ := exists_shrunk_tube T (ι '' U) hOo fun s => by
    rw [hT]
    exact mem_image_of_mem ι (hfU s)
  have : Nonempty F'.total := ⟨f (Classical.choice (by
    have : Nontrivial (EuclideanSpace ℝ (Fin (k + 1))) := by
      have : Nonempty (Fin (k + 1)) := ⟨0⟩
      infer_instance
    exact (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype))⟩
  set G := invFunOn ι (U : Set F'.total) with hG
  have hGmem : ∀ p, G (T'.toFun p) ∈ U := fun p =>
    invFunOn_mem (hrange (mem_range_self p))
  have hGeq : ∀ p, ι (G (T'.toFun p)) = T'.toFun p := fun p =>
    invFunOn_eq (hrange (mem_range_self p))
  have hld : IsLocalDiffeomorph ((𝓡 (k + 1 - 1)).prod (𝓡 (k - 1 + 1))) (manifoldModel (n + 1)) ∞
      (G ∘ T'.toFun) := by
    intro p
    have hy := isLocalDiffeomorphAt_of_comp_val U ι ⟨G (T'.toFun p), hGmem p⟩
      (hι.isLocalDiffeomorph _)
    set Ψ := hy.localInverse with hΨ
    have hΨs : T'.toFun p ∈ Ψ.source := by
      have := hy.localInverse_mem_source
      rwa [show ι (G (T'.toFun p)) = T'.toFun p from hGeq p] at this
    have hΨp : Ψ (T'.toFun p) = G (T'.toFun p) := by
      have h := hy.localInverse_left_inv hy.localInverse_mem_target
      rwa [show ι (G (T'.toFun p)) = T'.toFun p from hGeq p] at h
    have hcomp : IsLocalDiffeomorphAt ((𝓡 (k + 1 - 1)).prod (𝓡 (k - 1 + 1)))
        (manifoldModel (n + 1)) ∞ (Ψ ∘ T'.toFun) p :=
      (T'.isSmoothOpenEmbedding.isLocalDiffeomorph p).comp (manifoldModel (n + 1)) _
        (Ψ.isLocalDiffeomorphAt _ _ _ hΨs)
    refine isLocalDiffeomorphAt_congr hcomp ?_
    have hc := T'.isSmoothOpenEmbedding.isOpenEmbedding.continuous
    have h₁ : ∀ᶠ q in 𝓝 p, T'.toFun q ∈ Ψ.source :=
      hc.continuousAt.preimage_mem_nhds (Ψ.open_source.mem_nhds hΨs)
    have h₂ : ∀ᶠ q in 𝓝 p, Ψ (T'.toFun q) ∈ U := by
      have hca : ContinuousAt (Ψ ∘ T'.toFun) p := hcomp.contMDiffAt.continuousAt
      refine hca.preimage_mem_nhds (U.isOpen.mem_nhds ?_)
      change Ψ (T'.toFun p) ∈ U
      rw [hΨp]
      exact hGmem p
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    exact hinjU hq₂ (hGmem q) ((hy.localInverse_right_inv hq₁).trans (hGeq q).symm)
  have hinj : Injective (G ∘ T'.toFun) := fun p q hpq => by
    refine T'.isSmoothOpenEmbedding.isOpenEmbedding.injective ?_
    rw [← hGeq p, ← hGeq q]
    exact congrArg ι hpq
  have hcontG : Continuous (G ∘ T'.toFun) := continuous_iff_continuousAt.2 fun p =>
    (hld p).contMDiffAt.continuousAt
  refine ⟨⟨T'.dim_eq, G ∘ T'.toFun,
    ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hcontG hinj hld.isOpenMap, hld⟩⟩,
    fun s => ?_⟩
  change G (T'.toFun (s, 0)) = f s
  refine hinjU (hGmem _) (hfU s) ?_
  rw [hGeq, hT', hT]
  rfl

end Filling

end Novikov.HomotopySphere.EvenSurgery
