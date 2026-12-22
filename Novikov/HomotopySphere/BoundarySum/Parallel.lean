module

public import Novikov.HomotopySphere.BoundarySum.Cover
public import Novikov.HomotopySphere.Gluing
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (CompactManifold IsSmoothOpenEmbedding)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}

omit [FiniteDimensional ℝ E] in
theorem exists_fibreMap_of_isSmoothOpenEmbedding {V₁ V : CompactManifold.{u} J} (P : Opens V₁)
    [Nonempty P] {o : P → V} (ho : IsSmoothOpenEmbedding J J o) (h : IsParallelizable V₁) :
    ∃ (F : TangentBundle J V → E) (Ψ : V × E → TangentBundle J V) (L : V → E →ₗ[ℝ] E),
      ContinuousOn F (Bundle.TotalSpace.proj ⁻¹' range o) ∧ ContinuousOn Ψ (range o ×ˢ univ) ∧
      (∀ v ∈ range o, Injective (L v)) ∧ (∀ v ∈ range o, ∀ w : E, F ⟨v, w⟩ = L v w) ∧
      ∀ v ∈ range o, ∀ c, (Ψ (v, c)).proj = v ∧ F (Ψ (v, c)) = c := by
  obtain ⟨Φ, hΦp, hΦl⟩ := h
  have hn : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hn0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
  obtain ⟨oi, hoi, hois⟩ := exists_smooth_inverse ho
  set g : V → V₁ := fun v => (oi v).1 with hg
  classical
  set f : V₁ → V := fun x => if h : x ∈ P then o ⟨x, h⟩ else o p₀ with hf
  have hfv : ∀ x (hx : x ∈ P), f x = o ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have hfs : ∀ x ∈ P, ContMDiffAt J J ∞ f x := fun x hx => by
    refine (contMDiffAt_subtype_iff (U := P) (x := ⟨x, hx⟩)).1 ?_
    exact (ho.isLocalDiffeomorph.contMDiff _).congr_of_eventuallyEq
      (Eventually.of_forall fun y => hfv y.1 y.2)
  have hgs : ∀ v ∈ range o, ContMDiffAt J J ∞ g v := by
    rintro _ ⟨a, rfl⟩
    exact contMDiff_subtype_val.contMDiffAt.comp _ (hois a)
  have hgf : ∀ x ∈ P, g (f x) = x := fun x hx => by
    change (oi (f x)).1 = x
    rw [hfv x hx, hoi]
  have hfg : ∀ v ∈ range o, f (g v) = v ∧ g v ∈ P := by
    rintro _ ⟨a, rfl⟩
    have e : g (o a) = a.1 := congrArg Subtype.val (hoi a)
    rw [e]
    exact ⟨hfv _ a.2, a.2⟩
  have hgO : ContMDiffOn J J ∞ g (range o) := fun v hv => (hgs v hv).contMDiffWithinAt
  have hfO : ContMDiffOn J J ∞ f P := fun x hx => (hfs x hx).contMDiffWithinAt
  have hO : IsOpen (range o) := ho.isOpenEmbedding.isOpen_range
  set F : TangentBundle J V → E := fun t => (Φ (tangentMapWithin J J g (range o) t)).2 with hF
  set Ψ : V × E → TangentBundle J V := fun p =>
    tangentMapWithin J J f P (Φ.symm (g p.1, p.2)) with hΨ
  have hΦs : ∀ q : V₁ × E, (Φ.symm q).proj = q.1 := fun q => by
    have h₁ := hΦp (Φ.symm q)
    rw [Φ.apply_symm_apply] at h₁
    exact h₁.symm
  let L : V → E →ₗ[ℝ] E := fun v =>
    ((hΦl (g v)).mk' _).comp
      (show E →L[ℝ] E from mfderivWithin J J g (range o) v).toLinearMap
  refine ⟨F, Ψ, L, ?_, ?_, ?_, fun v _ w => rfl, ?_⟩
  · exact (continuous_snd.comp Φ.continuous).comp_continuousOn
      (hgO.continuousOn_tangentMapWithin hn hO.uniqueMDiffOn)
  · have hgc : ContinuousOn (fun p : V × E => (g p.1, p.2)) (range o ×ˢ univ) :=
      (hgO.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd
    refine (hfO.continuousOn_tangentMapWithin hn P.isOpen.uniqueMDiffOn).comp
      (Φ.symm.continuous.comp_continuousOn hgc) fun p hp => ?_
    change (Φ.symm (g p.1, p.2)).proj ∈ (P : Set V₁)
    rw [hΦs]
    exact (hfg p.1 hp.1).2
  · rintro v hv
    have hdf : MDifferentiableAt J J f (g v) := (hfs _ (hfg v hv).2).mdifferentiableAt hn0
    have hdg : MDifferentiableAt J J g v := (hgs v hv).mdifferentiableAt hn0
    have e : f ∘ g =ᶠ[𝓝 v] id := by
      filter_upwards [hO.mem_nhds hv] with w hw
      exact (hfg w hw).1
    have hc := mfderiv_comp v hdf hdg
    rw [e.mfderiv_eq, mfderiv_id] at hc
    have hinj : Injective (show E →L[ℝ] E from mfderiv J J g v) := fun a b hab => by
      have ha := DFunLike.congr_fun hc a
      have hb := DFunLike.congr_fun hc b
      exact ha.trans ((congrArg (mfderiv J J f (g v)) hab).trans hb.symm)
    have hΦi : Injective fun w : E => (Φ ⟨g v, w⟩).2 := fun a b hab => by
      have h₁ : Φ ⟨g v, a⟩ = Φ ⟨g v, b⟩ :=
        Prod.ext ((hΦp ⟨g v, a⟩).trans (hΦp ⟨g v, b⟩).symm) hab
      exact eq_of_heq (Bundle.TotalSpace.mk.inj (Φ.injective h₁)).2
    change Injective ((fun w : E => (Φ ⟨g v, w⟩).2) ∘
      (show E →L[ℝ] E from mfderivWithin J J g (range o) v))
    rw [mfderivWithin_of_isOpen hO hv]
    exact hΦi.comp hinj
  · rintro v hv c
    set t := Φ.symm (g v, c) with ht
    have htp : t.proj = g v := hΦs _
    have htP : t.proj ∈ P := htp ▸ (hfg v hv).2
    have hΨv : Ψ (v, c) = ⟨f t.proj, mfderivWithin J J f P t.proj t.2⟩ := rfl
    have hp : (Ψ (v, c)).proj = v := by
      rw [hΨv]
      change f t.proj = v
      rw [htp]
      exact (hfg v hv).1
    refine ⟨hp, ?_⟩
    have hfo : f t.proj ∈ range o := by
      rw [htp, (hfg v hv).1]
      exact hv
    have hdg : MDifferentiableAt J J g (f t.proj) := (hgs _ hfo).mdifferentiableAt hn0
    have hdf : MDifferentiableAt J J f t.proj := (hfs _ htP).mdifferentiableAt hn0
    have e : g ∘ f =ᶠ[𝓝 t.proj] id := by
      filter_upwards [P.isOpen.mem_nhds htP] with x hx
      exact hgf x hx
    have hc' := mfderiv_comp t.proj hdg hdf
    rw [e.mfderiv_eq, mfderiv_id] at hc'
    have h₂ : tangentMapWithin J J g (range o) (Ψ (v, c)) = t := by
      rw [hΨv]
      refine Bundle.TotalSpace.ext (hgf _ htP) (heq_of_eq ?_)
      change mfderivWithin J J g (range o) (f t.proj) (mfderivWithin J J f P t.proj t.2) = t.2
      rw [mfderivWithin_of_isOpen hO hfo, mfderivWithin_of_isOpen P.isOpen htP]
      exact (DFunLike.congr_fun hc' t.2).symm
    change (Φ (tangentMapWithin J J g (range o) (Ψ (v, c)))).2 = c
    rw [h₂, ht, Φ.apply_symm_apply]

theorem isParallelizable_of_isSmoothOpenEmbedding_cover {V₁ V₂ V : CompactManifold.{u} J}
    (P₁ : Opens V₁) (P₂ : Opens V₂) {o₁ : P₁ → V} {o₂ : P₂ → V}
    (ho₁ : IsSmoothOpenEmbedding J J o₁) (ho₂ : IsSmoothOpenEmbedding J J o₂)
    (h₁ : IsParallelizable V₁) (h₂ : IsParallelizable V₂) (hc : range o₁ ∪ range o₂ = univ)
    [ContractibleSpace (range o₁ ∩ range o₂ : Set V)] : IsParallelizable V := by
  classical
  obtain ⟨⟨v₁, hv₁⟩, ⟨K⟩⟩ := id_nullhomotopic (range o₁ ∩ range o₂ : Set V)
  have : Nonempty P₁ := ⟨hv₁.1.choose⟩
  have : Nonempty P₂ := ⟨hv₁.2.choose⟩
  obtain ⟨F₁, Ψ₁, L₁, hF₁, -, hL₁, hFL₁, -⟩ := exists_fibreMap_of_isSmoothOpenEmbedding P₁ ho₁ h₁
  obtain ⟨F₂, Ψ₂, L₂, hF₂, hΨ₂, hL₂, hFL₂, hFΨ₂⟩ :=
    exists_fibreMap_of_isSmoothOpenEmbedding P₂ ho₂ h₂
  have hO₁ : IsOpen (range o₁) := ho₁.isOpenEmbedding.isOpen_range
  have hO₂ : IsOpen (range o₂) := ho₂.isOpenEmbedding.isOpen_range
  obtain ⟨lam, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed (X := V) hO₁.isClosed_compl
    hO₂.isClosed_compl (by
      refine disjoint_left.2 fun v h h' => ?_
      have hv : v ∈ range o₁ ∪ range o₂ := hc ▸ mem_univ v
      exact hv.elim h h')
  let μ : V → I := fun v => projIcc 0 1 zero_le_one (3 * lam v - 1)
  have hμ : Continuous μ :=
    continuous_projIcc.comp ((continuous_const.mul lam.continuous).sub continuous_const)
  have hμ0 : ∀ v, lam v ≤ 1 / 3 → unitInterval.symm (μ v) = 1 := fun v hv => by
    have e : μ v = 0 := projIcc_of_le_left zero_le_one (by linarith)
    rw [e, unitInterval.symm_zero]
  have hμ1 : ∀ v, 2 / 3 ≤ lam v → unitInterval.symm (μ v) = 0 := fun v hv => by
    have e : μ v = 1 := projIcc_of_right_le zero_le_one (by linarith)
    rw [e, unitInterval.symm_one]
  set v₀ : V := v₁ with hv₀
  have hv₀N : v₀ ∈ range o₁ ∩ range o₂ := hv₁
  let F : TangentBundle J V → E := fun t =>
    if hv : t.proj ∈ range o₁ ∩ range o₂ then
      F₁ (Ψ₂ ((K (unitInterval.symm (μ t.proj), ⟨t.proj, hv⟩)).1, F₂ t))
    else if t.proj ∈ range o₂ then F₁ (Ψ₂ (v₀, F₂ t)) else F₁ t
  have hback : ∀ t : TangentBundle J V, t.proj ∈ range o₂ → Ψ₂ (t.proj, F₂ t) = t := by
    rintro ⟨v, w⟩ hv
    change v ∈ range o₂ at hv
    obtain ⟨hp, hFp⟩ := hFΨ₂ v hv (F₂ ⟨v, w⟩)
    change Ψ₂ (v, F₂ ⟨v, w⟩) = ⟨v, w⟩
    generalize hs : Ψ₂ (v, F₂ ⟨v, w⟩) = s at hp hFp
    obtain ⟨x, z⟩ := s
    change x = v at hp
    subst hp
    have key : L₂ x z = L₂ x w :=
      (hFL₂ x hv z).symm.trans (hFp.trans (hFL₂ x hv w))
    rw [hL₂ x hv key]
  have hFN : ∀ (t : TangentBundle J V) (hv : t.proj ∈ range o₁ ∩ range o₂),
      F t = F₁ (Ψ₂ ((K (unitInterval.symm (μ t.proj), ⟨t.proj, hv⟩)).1, F₂ t)) :=
    fun t hv => dite_eq_left hv
  have hFs : ∀ t : TangentBundle J V, t.proj ∉ range o₁ → t.proj ∈ range o₂ →
      F t = F₁ (Ψ₂ (v₀, F₂ t)) := fun t h₁ h₂ =>
    (dite_eq_right fun h => h₁ h.1).trans (ite_eq_left h₂)
  have hFf : ∀ t : TangentBundle J V, t.proj ∉ range o₂ → F t = F₁ t := fun t h₂ =>
    (dite_eq_right fun h => h₂ h.2).trans (ite_eq_right h₂)
  have hF₂O : ∀ {S : Set (TangentBundle J V)}, (∀ t ∈ S, t.proj ∈ range o₂) →
      Continuous fun t : S => F₂ t.1 := fun hS =>
    hF₂.comp_continuous continuous_subtype_val fun t => hS _ t.2
  have hcomp : ∀ {S : Set (TangentBundle J V)} (a : S → V), Continuous a →
      (∀ t, a t ∈ range o₁ ∩ range o₂) → (∀ t ∈ S, t.proj ∈ range o₂) →
      Continuous fun t : S => F₁ (Ψ₂ (a t, F₂ t.1)) := fun a ha haN hS => by
    have hΨc : Continuous fun t => Ψ₂ (a t, F₂ t.1) :=
      hΨ₂.comp_continuous (ha.prodMk (hF₂O hS)) fun t => ⟨(haN t).2, mem_univ _⟩
    refine hF₁.comp_continuous hΨc fun t => ?_
    change (Ψ₂ (a t, F₂ t.1)).proj ∈ range o₁
    rw [(hFΨ₂ _ (haN t).2 _).1]
    exact (haN t).1
  have hproj : Continuous fun t : TangentBundle J V => t.proj :=
    FiberBundle.continuous_proj E (TangentSpace J)
  have hFc : Continuous F := by
    have key : ∀ (O : Set V), IsOpen O →
        Continuous (fun t : (Bundle.TotalSpace.proj ⁻¹' O : Set (TangentBundle J V)) => F t.1) →
        ∀ t : TangentBundle J V, t.proj ∈ O → ContinuousAt F t := fun O hOo hcont t ht =>
      (continuousOn_iff_continuous_domRestrict.2 hcont).continuousAt
        ((hOo.preimage hproj).mem_nhds ht)
    refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases hN : t.proj ∈ range o₁ ∩ range o₂
    · refine key _ (hO₁.inter hO₂) ?_ t hN
      have hp : Continuous fun s : (Bundle.TotalSpace.proj ⁻¹' (range o₁ ∩ range o₂) :
          Set (TangentBundle J V)) => s.1.proj := hproj.comp continuous_subtype_val
      have ha : Continuous fun s : (Bundle.TotalSpace.proj ⁻¹' (range o₁ ∩ range o₂) :
          Set (TangentBundle J V)) =>
          (K (unitInterval.symm (μ s.1.proj), ⟨s.1.proj, s.2⟩)).1 :=
        continuous_subtype_val.comp (K.continuous.comp
          ((unitInterval.continuous_symm.comp (hμ.comp hp)).prodMk (hp.subtype_mk _)))
      refine (hcomp _ ha (fun s => Subtype.coe_prop _) fun s hs => hs.2).congr fun s => ?_
      exact (hFN s.1 s.2).symm
    have hor : t.proj ∉ range o₁ ∨ t.proj ∉ range o₂ := not_and_or.1 hN
    rcases hor with ht | ht
    · refine key (lam ⁻¹' Iio (1 / 3) ∩ range o₂) ((isOpen_Iio.preimage lam.continuous).inter hO₂)
        ?_ t ⟨?_, ?_⟩
      · refine (hcomp (fun _ => v₀) continuous_const (fun _ => hv₀N) fun s hs => hs.2).congr
          fun s => ?_
        have hs2 : s.1.proj ∈ range o₂ := s.2.2
        have hlam : lam s.1.proj < 1 / 3 := s.2.1
        by_cases hs : s.1.proj ∈ range o₁ ∩ range o₂
        · refine Eq.trans ?_ (hFN s.1 hs).symm
          rw [hμ0 _ hlam.le, K.apply_one]
          rfl
        · exact (hFs s.1 (fun h => hs ⟨h, hs2⟩) hs2).symm
      · have e : lam t.proj = 0 := h0 ht
        change lam t.proj < 1 / 3
        rw [e]
        norm_num
      · have hv : t.proj ∈ range o₁ ∪ range o₂ := hc ▸ mem_univ _
        exact hv.resolve_left ht
    · refine key (lam ⁻¹' Ioi (2 / 3) ∩ range o₁) ((isOpen_Ioi.preimage lam.continuous).inter hO₁)
        ?_ t ⟨?_, ?_⟩
      · refine (hF₁.comp_continuous continuous_subtype_val fun s => s.2.2).congr fun s => ?_
        have hs1 : s.1.proj ∈ range o₁ := s.2.2
        have hlam : 2 / 3 < lam s.1.proj := s.2.1
        by_cases hs : s.1.proj ∈ range o₁ ∩ range o₂
        · refine Eq.trans ?_ (hFN s.1 hs).symm
          rw [hμ1 _ hlam.le, K.apply_zero]
          exact congrArg F₁ (hback s.1 hs.2).symm
        · exact (hFf s.1 fun h => hs ⟨hs1, h⟩).symm
      · have e : lam t.proj = 1 := h1 ht
        change 2 / 3 < lam t.proj
        rw [e]
        norm_num
      · have hv : t.proj ∈ range o₁ ∪ range o₂ := hc ▸ mem_univ _
        exact hv.resolve_right ht
  have hG : ∀ u ∈ range o₁ ∩ range o₂, ∃ T : E →ₗ[ℝ] E, Injective T ∧
      ∀ c, F₁ (Ψ₂ (u, c)) = T c := by
    intro u hu
    let A : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo (L₂ u) (hL₂ u hu.2)
    refine ⟨(L₁ u).comp A.symm.toLinearMap, (hL₁ u hu.1).comp A.symm.injective, fun c => ?_⟩
    have e : Ψ₂ (u, c) = ⟨u, A.symm c⟩ := by
      have h₁ := hback ⟨u, A.symm c⟩ hu.2
      have h₂ : F₂ ⟨u, A.symm c⟩ = c := (hFL₂ u hu.2 _).trans (A.apply_symm_apply c)
      rwa [h₂] at h₁
    rw [e]
    exact hFL₁ u hu.1 _
  have hL : ∀ v : V, ∃ L : E →ₗ[ℝ] E, Injective L ∧ ∀ w : E, F ⟨v, w⟩ = L w := by
    intro v
    by_cases hN : v ∈ range o₁ ∩ range o₂
    · obtain ⟨T, hT, hTc⟩ := hG _ (K (unitInterval.symm (μ v), ⟨v, hN⟩)).2
      refine ⟨T.comp (L₂ v), hT.comp (hL₂ v hN.2), fun w => ?_⟩
      exact (hFN ⟨v, w⟩ hN).trans ((hTc _).trans (congrArg T (hFL₂ v hN.2 w)))
    by_cases h2 : v ∈ range o₂
    · obtain ⟨T, hT, hTc⟩ := hG _ hv₀N
      refine ⟨T.comp (L₂ v), hT.comp (hL₂ v h2), fun w => ?_⟩
      exact (hFs ⟨v, w⟩ (fun h => hN ⟨h, h2⟩) h2).trans
        ((hTc _).trans (congrArg T (hFL₂ v h2 w)))
    have hv : v ∈ range o₁ := by
      have hv : v ∈ range o₁ ∪ range o₂ := hc ▸ mem_univ _
      exact hv.resolve_right h2
    exact ⟨L₁ v, hL₁ v hv, fun w => (hFf ⟨v, w⟩ h2).trans (hFL₁ v hv w)⟩
  choose L hLi hLv using hL
  exact isParallelizable_of_fibreMap V F hFc L hLv hLi

end Novikov.HomotopySphere
