module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.Exactness
public import Novikov.HomotopySphere.EvenSurgery.Disjoint.IntersectionSum
public import Novikov.HomotopySphere.EvenSurgery.Disjoint.Transverse
public import Novikov.HomotopySphere.EvenSurgery.SphereSumModel
public import Novikov.SmoothCobordism.Slide.Orientation
public import Novikov.SmoothCobordism.Slide.Reverse

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (SurgeryTube HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide

universe u

namespace Filling

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n} (F : Filling k M)

theorem exists_diffeomorph_disjoint (hk : 3 ≤ k) (h : k + k = n + 1)
    (f g : C(HandleSphere (k + 1), F.total)) (hf : F.IsEmbeddedSphere f)
    (hg : F.IsEmbeddedSphere g) (x y : F.homology) (hx : F.Carries f x) (hy : F.Carries g y)
    (hμ : ∃ μ, F.form x μ = 1) (h0 : F.form x y = 0) :
    ∃ Φ : F.total ≃ₘ⟮manifoldModel (n + 1), manifoldModel (n + 1)⟯ F.total,
      (⟨Φ, Φ.continuous⟩ : C(F.total, F.total)).Homotopic (ContinuousMap.id F.total) ∧
        Disjoint (range f) (range (Φ ∘ g)) := by
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 3 := ⟨k - 3, by omega⟩
  have hsc : SimplyConnectedSpace (ManifoldInterior (manifoldModel (n + 1)) F.total) :=
    F.simplyConnectedSpace_manifoldInterior (by omega)
  obtain ⟨μ, hμ⟩ := hμ
  obtain ⟨m, hm, hcm⟩ := F.exists_embeddedSphere hk h μ
  have emb (a : C(HandleSphere (s + 3 + 1), F.total)) (ha : F.IsEmbeddedSphere a) :
      Manifold.IsSmoothEmbedding (𝓡 (s + 3)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
        fun z => ManifoldInterior.mk (I := manifoldModel (n + 1)) (a z) (ha.isInteriorPoint z) := by
    refine isSmoothEmbedding_of_injective_mfderiv
      (fun z => ManifoldInterior.contMDiffAt_iff_val.2 (ha.contMDiff z))
      (fun z w hzw => ha.isEmbedding.injective (congrArg ManifoldInterior.val hzw))
      fun z => ?_
    have e := ManifoldInterior.mfderiv_eq_val (I := manifoldModel (n + 1))
      (K := 𝓡 (s + 3))
      (fun z => ManifoldInterior.mk (I := manifoldModel (n + 1)) (a z) (ha.isInteriorPoint z)) z
    intro v v' hv
    refine ha.injective_mfderiv z ?_
    exact ((DFunLike.congr_fun e v).symm.trans hv).trans (DFunLike.congr_fun e v')
  set f' : HandleSphere (s + 4) → ManifoldInterior (manifoldModel (n + 1)) F.total :=
    fun z => ManifoldInterior.mk (f z) (hf.isInteriorPoint z)
  set g' : HandleSphere (s + 4) → ManifoldInterior (manifoldModel (n + 1)) F.total :=
    fun z => ManifoldInterior.mk (g z) (hg.isInteriorPoint z)
  set m' : HandleSphere (s + 4) → ManifoldInterior (manifoldModel (n + 1)) F.total :=
    fun z => ManifoldInterior.mk (m z) (hm.isInteriorPoint z)
  have hf' := emb f hf
  have hg' := emb g hg
  have hm' := emb m hm
  obtain ⟨F₀, hF₀, hF₀0, hF₀c, htrg, htrm⟩ := exists_isotopy_transverse_pair
    (M := HandleSphere (s + 4)) (N := HandleSphere (s + 4)) (m := s + 3) (l := s + 3)
    (EV := Fin (n + 1) → ℝ) (g₁ := g') (g₂ := m') (f := f')
    (by rw [finrank_fin_fun]; omega) hg'.contMDiff hm'.contMDiff hf'.contMDiff
  obtain ⟨Φ₀, hΦ₀⟩ := exists_diffeomorph_slice F₀ hF₀ 1
  have eΦ₀ : ⇑Φ₀ = F₀.slice 1 := congrArg (fun e : _ ≃ₜ _ => ⇑e) hΦ₀
  have smooth₀ : ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (F₀.slice 1) :=
    eΦ₀ ▸ Φ₀.contMDiff
  have hg₁ : Manifold.IsSmoothEmbedding (𝓡 (s + 3)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (F₀.slice 1 ∘ g') :=
    eΦ₀ ▸ SmoothCobordism.isSmoothEmbedding_diffeomorph_comp Φ₀ hg'
  let ι : C(ManifoldInterior (manifoldModel (n + 1)) F.total, F.total) :=
    ⟨ManifoldInterior.val, ManifoldInterior.continuous_val⟩
  have hι : IsOpenEmbedding ι := ManifoldInterior.isOpenEmbedding_val
  have push (a : C(HandleSphere (s + 3 + 1), F.total))
      (a' : HandleSphere (s + 4) → ManifoldInterior (manifoldModel (n + 1)) F.total)
      (ha' : Continuous a') (e : ∀ z, (a' z).val = a z) :
      (ι.comp ⟨F₀.slice 1 ∘ a', (F₀.slice 1).continuous.comp ha'⟩).Homotopic a := by
    have h₁ := ((ContinuousMap.Homotopic.refl ι).comp (homotopic_slice_one_id F₀ hF₀0)).comp
      (ContinuousMap.Homotopic.refl ⟨a', ha'⟩)
    have e' : (ι.comp (ContinuousMap.id _)).comp ⟨a', ha'⟩ = a := ContinuousMap.ext e
    rw [e'] at h₁
    exact h₁
  obtain ⟨t⟩ : Nonempty ((EuclideanSpace ℝ (Fin (s + 3)) × EuclideanSpace ℝ (Fin (s + 3)))
      ≃L[ℝ] (Fin (n + 1) → ℝ)) := by
    refine ⟨ContinuousLinearEquiv.ofFinrankEq ?_⟩
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_fin_fun]
    exact h
  obtain ⟨oM⟩ := nonempty_manifoldOrientation_sphere (s + 1)
  obtain ⟨oV⟩ := nonempty_manifoldOrientation_of_simplyConnected (E := Fin (n + 1) → ℝ)
    (V := ManifoldInterior (manifoldModel (n + 1)) F.total)
  let oN : NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, Fin (n + 1) → ℝ) f' :=
    pullbackNormalOrientation oV oM f' hf'.isEmbedding.continuous
  have hsheet := isSmoothSheet_of_isSmoothEmbedding hf'
  obtain ⟨z, δ, w, hz, hsum⟩ :=
    exists_intersection_sum (s + 1) t (ι := ι) (f := f') hι hsheet oM oN
  let a₁ : C(HandleSphere (s + 4), ManifoldInterior (manifoldModel (n + 1)) F.total) :=
    ⟨F₀.slice 1 ∘ g', hg₁.isEmbedding.continuous⟩
  let b₁ : C(HandleSphere (s + 4), ManifoldInterior (manifoldModel (n + 1)) F.total) :=
    ⟨F₀.slice 1 ∘ m', (F₀.slice 1).continuous.comp hm'.isEmbedding.continuous⟩
  have sum₁ := hsum a₁ hg₁.contMDiff htrg
  have sum₂ := hsum b₁ (smooth₀.comp hm'.contMDiff) htrm
  set Na : ℤ := ∑ᶠ p : HandleSphere (s + 4) × HandleSphere (s + 4), ∑ᶠ _ : a₁ p.1 = f' p.2,
    intersectionSign t oM oN a₁ p.1 p.2 with hNa
  set Nb : ℤ := ∑ᶠ p : HandleSphere (s + 4) × HandleSphere (s + 4), ∑ᶠ _ : b₁ p.1 = f' p.2,
    intersectionSign t oM oN b₁ p.1 p.2
  have vanish (r : ℤ) (hr : r • δ = 0) : r = 0 := by
    obtain ⟨c, hc, hcμ⟩ := hcm
    obtain ⟨d, hd⟩ := hz c
    have e₁ : Homology.map ℤ m (s + 3) z =
        Homology.map ℤ (ι.comp b₁) (s + 3) z :=
      LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ
        (push m m' hm'.isEmbedding.continuous fun _ => rfl).symm (s + 3)) z
    have eμ : μ = d • Homology.map ℤ (ι.comp b₁) (s + 3) z := by
      rw [← hcμ, hd, map_zsmul]
      exact congrArg (d • ·) e₁
    have : (supportedComplex ℤ (range (ι ∘ f'))ᶜ).projection.homologyMap (s + 3) (r • μ) = 0 := by
      rw [eμ, map_zsmul, map_zsmul]
      refine (congrArg (fun a => r • d • a) sum₂).trans ?_
      linear_combination (norm := module) (d * ((w : ℤ) * Nb)) • hr
    obtain ⟨y', hy'⟩ := (projection_homologyMap_eq_zero_iff _ _ _).1 this
    have h₂ := F.form_eq_zero_of_mem_range_complement hk h f hf x hx y'
    change F.form x (Homology.map ℤ (Chains.inclusion (range (ι ∘ f'))ᶜ) (s + 3) y') = 0 at h₂
    rw [hy', map_zsmul, hμ] at h₂
    exact (mul_one r).symm.trans h₂
  have hNa0 : Na = 0 := by
    obtain ⟨c, hc, hcy⟩ := hy
    obtain ⟨d, hd⟩ := AddSubgroup.mem_zmultiples_iff.1 (hc ▸ AddSubgroup.mem_top z)
    have e₁ : Homology.map ℤ (ι.comp a₁) (s + 3) z = d • y := by
      refine (LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ
        (push g g' hg'.isEmbedding.continuous fun _ => rfl) (s + 3)) z).trans ?_
      rw [← hd, map_zsmul, hcy]
    have e₂ : (supportedComplex ℤ (range (ι ∘ f'))ᶜ).projection.homologyMap (s + 3) y = 0 :=
      (projection_homologyMap_eq_zero_iff _ _ _).2
        (F.exists_lift_to_complement hk h f hf x y hx h0)
    have e₃ : ((w : ℤ) * Na) • δ = 0 := by
      refine sum₁.symm.trans ?_
      refine (congrArg _ e₁).trans ?_
      rw [map_zsmul, e₂]
      exact smul_zero d
    exact (mul_eq_zero.1 (vanish _ e₃)).resolve_left w.ne_zero
  obtain ⟨v₀⟩ : Nonempty (ManifoldInterior (manifoldModel (n + 1)) F.total) := inferInstance
  let m₀ : HandleSphere (s + 4) := Classical.arbitrary _
  let δ₁ : Path v₀ ((F₀.slice 1 ∘ g') m₀) := PathConnectedSpace.somePath _ _
  let δ₂ : Path (f' m₀) v₀ := PathConnectedSpace.somePath _ _
  have hfin := finite_crossings (s + 1) t hsheet a₁ hg₁.contMDiff htrg
  have helem : intersectionElement (q := s + 1) (s := s) t oM oN hg₁.isEmbedding.continuous
      hf'.isEmbedding.continuous δ₁ δ₂ = 0 := by
    have one (γ : FundamentalGroup (ManifoldInterior (manifoldModel (n + 1)) F.total) v₀) :
        γ = 1 :=
      congrArg FundamentalGroup.fromPath
        (Subsingleton.elim (FundamentalGroup.toPath γ) (FundamentalGroup.toPath 1))
    have e₁ : intersectionElement (q := s + 1) (s := s) t oM oN hg₁.isEmbedding.continuous
        hf'.isEmbedding.continuous δ₁ δ₂ = MonoidAlgebra.singleAddHom 1 Na := by
      rw [hNa, map_finsum]
      · refine finsum_congr fun p => ?_
        rw [AddMonoidHom.map_finsum_Prop]
        refine finsum_congr fun h' => ?_
        rw [one (crossingElement _ _ _ _ _ _ h')]
        rfl
      · refine hfin.subset fun p hp => ?_
        by_contra hn
        have : IsEmpty (a₁ p.1 = f' p.2) := ⟨hn⟩
        exact hp (finsum_of_isEmpty _)
    rw [e₁, hNa0, map_zero]
  obtain ⟨F₁, hF₁, hF₁0, hF₁c, -, -, hdisj⟩ :=
    exists_isotopy_disjoint_of_intersectionElement_eq_zero (q := s + 1) (s := s) (α := 1)
      (β := 0) (EV := Fin (n + 1) → ℝ) (by rw [finrank_fin_fun]; omega) hg₁
      (t := fun _ => f') (fun _ => hf') (Subsingleton.pairwise) (fun _ => htrg)
      (fun h₀ => absurd h₀ (Nat.succ_ne_zero s)) (g := Fin.elim0) (fun b => b.elim0)
      (fun b => b.elim0) (fun b => b.elim0) t oM (fun _ => oN) δ₁ (fun _ => δ₂)
      (fun _ => helem)
  obtain ⟨G₀, hG₀, hG₀0, -, hG₀v⟩ :=
    exists_isotopy_extend (I := manifoldModel (n + 1)) F₀ hF₀ hF₀0 hF₀c
  obtain ⟨G₁, hG₁, hG₁0, -, hG₁v⟩ :=
    exists_isotopy_extend (I := manifoldModel (n + 1)) F₁ hF₁ hF₁0 hF₁c
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_diffeomorph_slice G₀ hG₀ 1
  obtain ⟨Ψ₁, hΨ₁⟩ := exists_diffeomorph_slice G₁ hG₁ 1
  have eΨ₀ (p : F.total) : Ψ₀ p = G₀.slice 1 p := DFunLike.congr_fun hΨ₀ p
  have eΨ₁ (p : F.total) : Ψ₁ p = G₁.slice 1 p := DFunLike.congr_fun hΨ₁ p
  refine ⟨Ψ₀.trans Ψ₁, ?_, ?_⟩
  · have e : (⟨Ψ₀.trans Ψ₁, (Ψ₀.trans Ψ₁).continuous⟩ : C(F.total, F.total)) =
        (⟨G₁.slice 1, (G₁.slice 1).continuous⟩ : C(F.total, F.total)).comp
          ⟨G₀.slice 1, (G₀.slice 1).continuous⟩ := by
      ext p
      change Ψ₁ (Ψ₀ p) = G₁.slice 1 (G₀.slice 1 p)
      rw [eΨ₁, eΨ₀]
    rw [e]
    exact (homotopic_slice_one_id G₁ hG₁0).comp (homotopic_slice_one_id G₀ hG₀0)
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have e : (Ψ₀.trans Ψ₁) (g b) = (F₁.slice 1 (F₀.slice 1 (g' b))).val := by
      change Ψ₁ (Ψ₀ (g' b).val) = _
      rw [eΨ₀, hG₀v, eΨ₁, hG₁v]
    refine Set.disjoint_left.1 (hdisj 0) ⟨b, rfl⟩ ⟨a, ?_⟩
    exact ManifoldInterior.val_injective (hb.symm.trans e)

end Filling

end Novikov.HomotopySphere.EvenSurgery
