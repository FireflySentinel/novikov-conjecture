module

public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace CategoryTheory unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped ContinuousMap

namespace Novikov.SmoothCobordism.Slide

universe u

theorem bijective_fundamentalGroup_map_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) (x : X) :
    Bijective (FundamentalGroup.map e.toFun x) := by
  have h := (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.map_bijective
    (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)
  refine ⟨fun a b hab => End.ext (h.1 (congrArg End.asHom hab)), fun y => ?_⟩
  obtain ⟨g, hg⟩ := h.2 y.asHom
  exact ⟨End.of g, End.ext hg⟩

theorem locallyPathConnectedSpace_of_isLocalHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyPathConnectedSpace Y] {f : X → Y} (h : IsLocalHomeomorph f) :
    LocallyPathConnectedSpace X :=
  let _ : ChartedSpace Y X :=
    { atlas := range fun x => (h x).choose
      chartAt := fun x => (h x).choose
      mem_chart_source := fun x => (h x).choose_spec.1
      chart_mem_atlas := fun x => mem_range_self x }
  ChartedSpace.locallyPathConnectedSpace Y X

theorem stronglyLocallyContractibleSpace_of_convex {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set F} (hs : Convex ℝ s) : StronglyLocallyContractibleSpace s := by
  refine .of_bases (p := fun _ r => (0 : ℝ) < r) (s := fun x r => Metric.ball x r)
    (fun x => Metric.nhds_basis_ball) fun x r hr => ?_
  have himage : (Subtype.val : s → F) '' Metric.ball x r = Metric.ball x.val r ∩ s := by
    ext v
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ ⟨hw, w.2⟩, fun ⟨h1, h2⟩ => ⟨⟨v, h2⟩, h1, rfl⟩⟩
  have : ContractibleSpace ((Subtype.val : s → F) '' Metric.ball x r) := by
    rw [himage]
    exact ((convex_ball _ _).inter hs).contractibleSpace ⟨x.val, Metric.mem_ball_self hr, x.2⟩
  exact (IsEmbedding.subtypeVal.homeomorphImage (Metric.ball x r)).contractibleSpace_iff.mpr this

theorem subsingleton_relative_of_bijective {X : Type u} [TopologicalSpace X] (U : Set X)
    (h : ∀ n, Bijective (Homology.map ℤ (ContinuousMap.mk (Subtype.val : U → X)
      continuous_subtype_val) n)) (n : ℕ) :
    Subsingleton (Relative.Homology ℤ U n) := by
  have hsurj : ∀ m, Surjective ((supportedComplex ℤ U).inclusion.homologyMap m) := by
    intro m z
    obtain ⟨y, hy⟩ := (h m).2 z
    exact ⟨_, (Relative.inclusion_subspaceEquiv ℤ U m y).trans hy⟩
  have hinj : ∀ m, Injective ((supportedComplex ℤ U).inclusion.homologyMap m) := by
    intro m a b hab
    obtain ⟨a, rfl⟩ := (Relative.subspaceEquiv ℤ U m).surjective a
    obtain ⟨b, rfl⟩ := (Relative.subspaceEquiv ℤ U m).surjective b
    rw [Relative.inclusion_subspaceEquiv, Relative.inclusion_subspaceEquiv] at hab
    exact congrArg _ ((h m).1 hab)
  have S := (supportedComplex ℤ U).shortExact
  have hproj : ∀ m z, (supportedComplex ℤ U).projection.homologyMap m z = 0 := by
    intro m z
    obtain ⟨a, rfl⟩ := hsurj m z
    exact (S.exact_middle m).apply_apply_eq_zero a
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨y, rfl⟩ : ∃ y, (supportedComplex ℤ U).projection.homologyMap n y = z := by
    cases n with
    | zero => exact S.surjective_zero z
    | succ n =>
      refine (S.exact_right n z).mp (hinj n ?_)
      rw [map_zero]
      exact (S.exact_left n).apply_apply_eq_zero z
  exact hproj n y

theorem subsingleton_relative_of_homotopyEquiv {W N : Type u} [TopologicalSpace W]
    [TopologicalSpace N] [PathConnectedSpace N] [LocallyPathConnectedSpace W]
    (e : N ≃ₕ W) (hemb : IsEmbedding e.toFun) {E π : Type u} [TopologicalSpace E]
    [SimplyConnectedSpace E] [Group π] [MulAction π E] [ContinuousConstSMul π E] (p : C(E, W))
    (hp : IsQuotientCoveringMap p π) (n : ℕ) :
    Subsingleton (Relative.Homology ℤ (p ⁻¹' range e.toFun) n) := by
  set ι := e.toFun with hι
  set r := e.invFun with hr
  have cov : IsCoveringMap p := hp.isCoveringMap
  have : LocallyPathConnectedSpace E :=
    locallyPathConnectedSpace_of_isLocalHomeomorph cov.isLocalHomeomorph
  set U : Set E := p ⁻¹' range ι with hU
  let j : N ≃ₜ range ι := hemb.toHomeomorph
  let q : C(U, N) := ⟨fun u => j.symm ⟨p u.1, u.2⟩, j.symm.continuous.comp
    ((p.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hq : ∀ u : U, ι (q u) = p u.1 := fun u =>
    congrArg Subtype.val (j.apply_symm_apply ⟨p u.1, u.2⟩)
  have covq : IsCoveringMap q := by
    have h := (cov.restrictPreimage (range ι)).homeomorph_comp j.symm
    exact h
  have hsmul : ∀ (g : π) (y : E), p (g • y) = p y := fun g y =>
    hp.apply_eq_iff_mem_orbit.mpr (MulAction.mem_orbit y g)
  obtain ⟨H⟩ := e.right_inv
  let K : C(I × E, W) := ⟨fun z => H (σ z.1, p z.2),
    H.continuous.comp ((continuous_symm.comp continuous_fst).prodMk
      (p.continuous.comp continuous_snd))⟩
  have hK0 : ∀ y, K (0, y) = p (ContinuousMap.id E y) := by
    intro y
    change H (σ 0, p y) = p y
    rw [symm_zero, H.apply_one]
    rfl
  set Kl := cov.liftHomotopy K (ContinuousMap.id E) hK0 with hKl
  have hKp : ∀ t y, p (Kl (t, y)) = H (σ t, p y) := fun t y =>
    congrFun (cov.liftHomotopy_lifts K (ContinuousMap.id E) hK0) (t, y)
  have hKz : ∀ y, Kl (0, y) = y := fun y => cov.liftHomotopy_zero K (ContinuousMap.id E) hK0 y
  have hρmem : ∀ y, Kl (1, y) ∈ U := by
    intro y
    refine ⟨r (p y), ?_⟩
    rw [hKp, symm_one, H.apply_zero]
    rfl
  let ρ : C(E, U) := ⟨fun y => ⟨Kl (1, y), hρmem y⟩,
    (Kl.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk hρmem⟩
  let i : C(U, E) := ⟨Subtype.val, continuous_subtype_val⟩
  have hiρ : (i.comp ρ).Homotopic (ContinuousMap.id E) :=
    ContinuousMap.Homotopic.symm ⟨⟨Kl, hKz, fun _ => rfl⟩⟩
  obtain ⟨G⟩ := e.left_inv
  let M : C(I × U, N) := ⟨fun z => G (σ z.1, q z.2),
    G.continuous.comp ((continuous_symm.comp continuous_fst).prodMk
      (q.continuous.comp continuous_snd))⟩
  have hM0 : ∀ u, M (0, u) = q (ContinuousMap.id U u) := by
    intro u
    change G (σ 0, q u) = q u
    rw [symm_zero, G.apply_one]
    rfl
  set Ml := covq.liftHomotopy M (ContinuousMap.id U) hM0 with hMl
  have hMp : ∀ t u, q (Ml (t, u)) = G (σ t, q u) := fun t u =>
    congrFun (covq.liftHomotopy_lifts M (ContinuousMap.id U) hM0) (t, u)
  have hMz : ∀ u, Ml (0, u) = u := fun u => covq.liftHomotopy_zero M (ContinuousMap.id U) hM0 u
  let m1 : C(U, U) := ⟨fun u => Ml (1, u), Ml.continuous.comp (continuous_const.prodMk
    continuous_id)⟩
  have hm1 : m1.Homotopic (ContinuousMap.id U) :=
    ContinuousMap.Homotopic.symm ⟨⟨Ml, hMz, fun _ => rfl⟩⟩
  have hπ₁ : ∀ x : N, Surjective (FundamentalGroup.map ι x) := fun x =>
    (bijective_fundamentalGroup_map_of_homotopyEquiv e x).2
  have hUpc : PathConnectedSpace U := by
    have hne : Nonempty U := by
      have x₀ : N := Classical.choice PathConnectedSpace.nonempty
      obtain ⟨y, hy⟩ := hp.surjective (ι x₀)
      exact ⟨⟨y, x₀, hy.symm⟩⟩
    refine ⟨hne, fun u₀ u₁ => ?_⟩
    let α : Path (q u₀) (q u₁) := PathConnectedSpace.somePath _ _
    have hα0 : α.toContinuousMap 0 = q u₀ := α.source
    set a := covq.liftPath α.toContinuousMap u₀ hα0 with ha
    have haq : ∀ t, q (a t) = α t := fun t =>
      congrFun (covq.liftPath_lifts α.toContinuousMap u₀ hα0) t
    have ha0 : a 0 = u₀ := covq.liftPath_zero α.toContinuousMap u₀ hα0
    set u' := a 1 with hu'
    have hpu' : p u'.1 = p u₁.1 := by
      rw [← hq, ← hq, haq]
      exact congrArg ι α.target
    have h₀' : Joined u₀ u' :=
      ⟨{ toFun := a
         continuous_toFun := a.continuous
         source' := ha0
         target' := rfl }⟩
    refine h₀'.trans (Joined.symm ?_)
    let β : Path u₁.1 u'.1 := PathConnectedSpace.somePath _ _
    let ℓ : Path (ι (q u₁)) (ι (q u₁)) := (β.map p.continuous).cast (hq u₁) ((hq u₁).trans hpu'.symm)
    obtain ⟨g, hg⟩ := hπ₁ (q u₁) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))
    obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
    have hg' : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) := by
      rw [hδ]
    have hhom : (δ.map ι.continuous).Homotopic ℓ := by
      rw [hg'] at hg
      exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath hg)
    have hδ0 : δ.toContinuousMap 0 = q u₁ := δ.source
    set d := covq.liftPath δ.toContinuousMap u₁ hδ0 with hd
    have hdq : ∀ t, q (d t) = δ t := fun t =>
      congrFun (covq.liftPath_lifts δ.toContinuousMap u₁ hδ0) t
    have hd0 : d 0 = u₁ := covq.liftPath_zero δ.toContinuousMap u₁ hδ0
    have hend : (d 1).1 = u'.1 := by
      have h₁ : (δ.map ι.continuous).toContinuousMap 0 = p u₁.1 :=
        (δ.map ι.continuous).source.trans (hq u₁)
      have h₂ : ℓ.toContinuousMap 0 = p u₁.1 := ℓ.source.trans (hq u₁)
      have h := cov.liftPath_apply_one_eq_of_homotopicRel hhom u₁.1 h₁ h₂
      have e₁ : (ContinuousMap.mk (fun t => (d t).1)
          (continuous_subtype_val.comp d.continuous)) =
          cov.liftPath (δ.map ι.continuous).toContinuousMap u₁.1 h₁ := by
        refine (cov.eq_liftPath_iff' h₁).mpr ⟨?_, congrArg Subtype.val hd0⟩
        funext t
        change p (d t).1 = ι (δ t)
        rw [← hq, hdq]
      have e₂ : β.toContinuousMap = cov.liftPath ℓ.toContinuousMap u₁.1 h₂ :=
        (cov.eq_liftPath_iff' h₂).mpr ⟨rfl, β.source⟩
      rw [← e₁, ← e₂] at h
      exact h.trans β.target
    have hd1 : d 1 = u' := Subtype.ext hend
    exact ⟨{ toFun := d
             continuous_toFun := d.continuous
             source' := hd0
             target' := hd1 }⟩
  obtain ⟨u₀⟩ := hUpc.nonempty
  have hlift : q (ρ (i u₀)) = q (m1 u₀) := by
    have h₁ : q (ρ (i u₀)) = r (ι (q u₀)) := by
      apply hemb.injective
      rw [hq]
      change p (Kl (1, u₀.1)) = ι (r (ι (q u₀)))
      rw [hKp, symm_one, H.apply_zero, hq]
      rfl
    have h₂ : q (m1 u₀) = r (ι (q u₀)) := by
      change q (Ml (1, u₀)) = _
      rw [hMp, symm_one, G.apply_zero]
      rfl
    rw [h₁, h₂]
  obtain ⟨g, hg⟩ : ∃ g : π, g • (m1 u₀).1 = (ρ (i u₀)).1 := by
    have h : p (ρ (i u₀)).1 = p (m1 u₀).1 := by
      rw [← hq, ← hq, hlift]
    exact MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp h)
  have hgU : ∀ (g : π), MapsTo (fun y : E => g • y) U U := by
    intro g y hy
    change p (g • y) ∈ range ι
    rw [hsmul]
    exact hy
  let T : C(U, U) := ⟨fun u => ⟨g • u.1, hgU g u.2⟩,
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  let T' : C(U, U) := ⟨fun u => ⟨g⁻¹ • u.1, hgU g⁻¹ u.2⟩,
    ((continuous_const_smul g⁻¹).comp continuous_subtype_val).subtype_mk _⟩
  have hρi : ρ.comp i = T.comp m1 := by
    have hcomp : q ∘ (ρ.comp i) = q ∘ (T.comp m1) := by
      funext u
      apply hemb.injective
      change ι (q (ρ (i u))) = ι (q (T (m1 u)))
      rw [hq, hq]
      change p (Kl (1, u.1)) = p (g • (Ml (1, u)).1)
      rw [hKp, hsmul, symm_one, H.apply_zero, ← hq (Ml (1, u)), hMp, symm_one, G.apply_zero]
      change ι (r (p u.1)) = ι (r (ι (q u)))
      rw [hq]
    refine DFunLike.coe_injective (covq.eq_of_comp_eq (ρ.comp i).continuous (T.comp m1).continuous
      hcomp u₀ (Subtype.ext ?_))
    exact hg.symm
  refine subsingleton_relative_of_bijective U (fun m => ?_) n
  have hi : Homology.map ℤ (ContinuousMap.mk (Subtype.val : U → E)
      continuous_subtype_val) m = Homology.map ℤ i m := rfl
  rw [hi]
  have h₁ : ∀ z, Homology.map ℤ i m (Homology.map ℤ ρ m z) = z := by
    intro z
    have h := LinearMap.congr_fun ((Homology.map_comp ℤ ρ i m).symm.trans
      ((Homology.map_eq_of_homotopic ℤ hiρ m).trans (Homology.map_id ℤ E m))) z
    exact h
  have h₂ : ∀ z, Homology.map ℤ ρ m (Homology.map ℤ i m z) =
      Homology.map ℤ T m z := by
    intro z
    have h : Homology.map ℤ (ρ.comp i) m = Homology.map ℤ T m := by
      rw [hρi, Homology.map_comp, Homology.map_eq_of_homotopic ℤ hm1,
        Homology.map_id, LinearMap.comp_id]
    have h' := LinearMap.congr_fun ((Homology.map_comp ℤ i ρ m).symm.trans h) z
    exact h'
  have hT : ∀ z, Homology.map ℤ T' m (Homology.map ℤ T m z) = z := by
    intro z
    have h : T'.comp T = ContinuousMap.id U :=
      ContinuousMap.ext fun u => Subtype.ext (inv_smul_smul g u.1)
    have h' := LinearMap.congr_fun ((Homology.map_comp ℤ T T' m).symm.trans
      ((congrArg (fun f => Homology.map ℤ f m) h).trans (Homology.map_id ℤ U m))) z
    exact h'
  refine ⟨fun a b hab => ?_, fun z => ⟨_, h₁ z⟩⟩
  have h := congrArg (Homology.map ℤ ρ m) hab
  rw [h₂, h₂] at h
  rw [← hT a, ← hT b, h]

end Novikov.SmoothCobordism.Slide
