module

public import Novikov.HomotopySphere.EvenSurgery.Spheres
public import Novikov.HomotopySphere.EvenSurgery.Naturality
public import Novikov.HomotopySphere.OddSurgery.Finiteness
public import Novikov.Fibering.Finiteness.Domination

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (CompactManifold HandleSphere)

universe u

theorem projective_singularComplex (R : Type) [CommRing R] (X : Type*) [TopologicalSpace X]
    (i : ℕ) : Module.Projective R ((singularComplex R X).M i) :=
  inferInstanceAs (Module.Projective R (SingularSimplex X i →₀ R))

theorem mem_supportedIn_of_push {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : Injective f) (S : Set Y) (n : ℕ) (c : Chains ℤ X n)
    (hc : push ℤ f n c ∈ supportedIn ℤ S n) : c ∈ supportedIn ℤ (f ⁻¹' S) n := by
  classical
  have hi : Injective (f.comp : SingularSimplex X n → SingularSimplex Y n) := fun a b h =>
    ContinuousMap.ext fun t => hf (DFunLike.congr_fun h t)
  have e : push ℤ f n c = Finsupp.mapDomain f.comp c := by
    refine LinearMap.congr_fun (show push ℤ f n = Finsupp.lmapDomain ℤ ℤ f.comp from
      Chains.hom_ext fun s => ?_) c
    rw [push_generator]
    exact (Finsupp.mapDomain_single (f := f.comp) (a := s) (b := (1 : ℤ))).symm
  refine (Finsupp.mem_supported ℤ c).2 fun s hs t => ?_
  have h := (Finsupp.mem_supported ℤ _).1 hc
  rw [e, Finsupp.mapDomain_support_of_injective hi] at h
  exact h (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hs))) t

theorem exists_cochain_of_vanishing_on_cycles (R : Type) [CommRing R] (X : Type*)
    [TopologicalSpace X] (j : ℕ) (h0 : Module.Projective R (Homology R X 0))
    (hH : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology R X i))
    (ψ : Chains R X (j + 1) →ₗ[R] R)
    (hψ : ∀ z : Chains R X (j + 1), Chains.boundary R j z = 0 → ψ z = 0) :
    ∃ χ : Chains R X j →ₗ[R] R, ∀ c, χ (Chains.boundary R j c) = ψ c := by
  set A := singularComplex R X with hA
  have : ∀ i, Module.Projective R (A.M i) := projective_singularComplex R X
  obtain ⟨r, hr⟩ := exists_retraction_boundaries A (j + 1) h0 hH j j.lt_succ_self
  have : Module.Projective R (A.boundaries j) :=
    Module.Projective.of_split (A.boundaries j).subtype r (LinearMap.ext hr)
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property (A.d j).rangeRestrict LinearMap.id
    (A.d j).surjective_rangeRestrict
  refine ⟨ψ ∘ₗ sec ∘ₗ r, fun c => ?_⟩
  have hmem : A.d j c ∈ A.boundaries j := ⟨c, rfl⟩
  have hr' : r (A.d j c) = ⟨_, hmem⟩ := hr ⟨_, hmem⟩
  have hd : A.d j (sec ⟨_, hmem⟩) = A.d j c :=
    congrArg Subtype.val (LinearMap.congr_fun hsec ⟨_, hmem⟩)
  let s₀ : Chains R X (j + 1) := sec ⟨_, hmem⟩
  have h1 := hψ (s₀ - c) (by
    change A.d j (s₀ - c : A.M (j + 1)) = 0
    exact (map_sub (A.d j) _ _).trans (sub_eq_zero.2 hd))
  change ψ (sec (r (A.d j c))) = ψ c
  rw [hr']
  exact sub_eq_zero.1 ((map_sub ψ s₀ c).symm.trans h1)

theorem exists_retraction_near_embedded_sphere {m k : ℕ}
    (V : CompactManifold.{u} (manifoldModel (m + 1))) (f : C(HandleSphere (k + 1), V))
    (hf : IsEmbedding f) (O : Set V) (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ (U : Set V) (ρ : C(U, HandleSphere (k + 1))) (H : C(I × U, O)), IsOpen U ∧
      range f ⊆ U ∧ (∀ x : U, (H (0, x)).1 = x.1) ∧ ∀ x : U, (H (1, x)).1 = f (ρ x) := by
  have hclosed : IsClosedEmbedding f := f.continuous.isClosedEmbedding hf.injective
  obtain ⟨g, hg⟩ : ∃ g : C(V, EuclideanSpace ℝ (Fin (k + 1))),
      g.comp f = ⟨Subtype.val, continuous_subtype_val⟩ :=
    ContinuousMap.exists_extension hclosed ⟨Subtype.val, continuous_subtype_val⟩
  have hgf (s : HandleSphere (k + 1)) : g (f s) = s.1 := DFunLike.congr_fun hg s
  have hsn (s : HandleSphere (k + 1)) : ‖(s : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 s.2
  set Ω : Set V := {x | g x ≠ 0} with hΩ
  have hΩo : IsOpen Ω := isOpen_ne.preimage g.continuous
  have hfΩ : range f ⊆ Ω := by
    rintro _ ⟨s, rfl⟩ h0
    have h1 := hsn s
    rw [← hgf, h0, norm_zero] at h1
    exact zero_ne_one h1
  let ρ₀ : C(Ω, HandleSphere (k + 1)) :=
    ⟨fun x => ⟨‖g x.1‖⁻¹ • g x.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x.2)])⟩,
      (((g.continuous.comp continuous_subtype_val).norm.inv₀ fun x =>
        norm_ne_zero_iff.2 x.2).smul (g.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hρf (s : HandleSphere (k + 1)) (hs : f s ∈ Ω) : ρ₀ ⟨f s, hs⟩ = s := by
    refine Subtype.ext ?_
    change ‖g (f s)‖⁻¹ • g (f s) = s.1
    rw [hgf, hsn, inv_one, one_smul]
  obtain ⟨N, W, hW, i, r, hr⟩ :=
    Novikov.Fibering.Finiteness.isEuclideanNeighborhoodRetract_compactManifold_halfSpace
      (M := V) (k := m)
  set P : I × Ω → (Fin N → ℝ) := fun p =>
    (1 - (p.1 : ℝ)) • (i p.2.1 : Fin N → ℝ) + (p.1 : ℝ) • (i (f (ρ₀ p.2)) : Fin N → ℝ) with hP
  have hPc : Continuous P := by
    have h1 : Continuous fun p : I × Ω => (i p.2.1 : Fin N → ℝ) :=
      continuous_subtype_val.comp (i.continuous.comp (continuous_subtype_val.comp continuous_snd))
    have h2 : Continuous fun p : I × Ω => (i (f (ρ₀ p.2)) : Fin N → ℝ) :=
      continuous_subtype_val.comp (i.continuous.comp (f.continuous.comp
        (ρ₀.continuous.comp continuous_snd)))
    have h3 : Continuous fun p : I × Ω => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h3).smul h1).add (h3.smul h2)
  set D : Set (I × Ω) := P ⁻¹' W with hD
  have hDo : IsOpen D := hW.preimage hPc
  let G : D → V := fun p => r ⟨P p.1, p.2⟩
  have hGc : Continuous G := r.continuous.comp ((hPc.comp continuous_subtype_val).subtype_mk _)
  set E : Set (I × Ω) := Subtype.val '' (G ⁻¹' O) with hE
  have hEo : IsOpen E := hDo.isOpenMap_subtype_val _ (hO.preimage hGc)
  have hfix (t : I) (x : Ω) (hx : x.1 ∈ range f) : (t, x) ∈ E := by
    obtain ⟨s, hs⟩ := hx
    have hxs : ρ₀ x = s := by
      have e : x = ⟨f s, hs ▸ x.2⟩ := Subtype.ext hs.symm
      rw [e, hρf]
    have hPx : P (t, x) = (i x.1 : Fin N → ℝ) := by
      change (1 - (t : ℝ)) • (i x.1 : Fin N → ℝ) + (t : ℝ) • (i (f (ρ₀ x)) : Fin N → ℝ) = _
      rw [hxs, hs, ← add_smul, sub_add_cancel, one_smul]
    have hmem : (t, x) ∈ D := by
      change P (t, x) ∈ W
      rw [hPx]
      exact (i x.1).2
    refine ⟨⟨(t, x), hmem⟩, ?_, rfl⟩
    have e : G ⟨(t, x), hmem⟩ = x.1 := by
      change r ⟨P (t, x), hmem⟩ = x.1
      rw [show (⟨P (t, x), hmem⟩ : W) = i x.1 from Subtype.ext hPx, hr]
    change G ⟨(t, x), hmem⟩ ∈ O
    rw [e]
    exact hfO ⟨s, hs⟩
  set A' : Set Ω := Subtype.val ⁻¹' range f with hA'
  have hA'c : IsCompact A' := hΩo.isOpenEmbedding_subtypeVal.isEmbedding.isInducing
    |>.isCompact_preimage' (isCompact_range f.continuous) (by
      rw [Subtype.range_coe]
      exact hfΩ)
  obtain ⟨a, b, -, hbo, ha, hb, hab⟩ := generalized_tube_lemma (isCompact_univ : IsCompact
    (univ : Set I)) hA'c hEo (fun p hp => hfix p.1 p.2 hp.2)
  set U : Set V := Subtype.val '' b with hU
  have hUo : IsOpen U := hΩo.isOpenMap_subtype_val _ hbo
  have hUΩ : U ⊆ Ω := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  let j : C(U, Ω) := ⟨Set.inclusion hUΩ, continuous_inclusion hUΩ⟩
  have hjb (x : U) : j x ∈ b := by
    obtain ⟨y, hy, e⟩ := x.2
    have : j x = y := Subtype.ext e.symm
    rwa [this]
  have hmemE (p : I × U) : (p.1, j p.2) ∈ E := hab ⟨ha (mem_univ _), hjb p.2⟩
  have hmemD (p : I × U) : (p.1, j p.2) ∈ D := by
    obtain ⟨q, -, hq⟩ := hmemE p
    exact hq ▸ q.2
  have hmemO (p : I × U) : G ⟨(p.1, j p.2), hmemD p⟩ ∈ O := by
    obtain ⟨q, hqO, hq⟩ := hmemE p
    have e : q = ⟨(p.1, j p.2), hmemD p⟩ := Subtype.ext hq
    exact e ▸ hqO
  let H : C(I × U, O) := ⟨fun p => ⟨G ⟨(p.1, j p.2), hmemD p⟩, hmemO p⟩,
    (hGc.comp ((continuous_fst.prodMk (j.continuous.comp continuous_snd)).subtype_mk _)).subtype_mk
      _⟩
  refine ⟨U, ρ₀.comp j, H, hUo, ?_, fun x => ?_, fun x => ?_⟩
  · intro y hy
    exact ⟨⟨y, hfΩ hy⟩, hb (show (⟨y, hfΩ hy⟩ : Ω) ∈ A' from hy), rfl⟩
  · change r ⟨P (0, j x), _⟩ = x.1
    have e : P (0, j x) = (i x.1 : Fin N → ℝ) := by
      change (1 - (0 : ℝ)) • (i x.1 : Fin N → ℝ) + (0 : ℝ) • (i (f (ρ₀ (j x))) : Fin N → ℝ) = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
    have h2 : (⟨P (0, j x), hmemD (0, x)⟩ : W) = i x.1 := Subtype.ext e
    rw [h2, hr]
  · change r ⟨P (1, j x), _⟩ = f (ρ₀ (j x))
    have e : P (1, j x) = (i (f (ρ₀ (j x))) : Fin N → ℝ) := by
      change (1 - (1 : ℝ)) • (i x.1 : Fin N → ℝ) + (1 : ℝ) • (i (f (ρ₀ (j x))) : Fin N → ℝ) = _
      rw [sub_self, zero_smul, one_smul, zero_add]
    have h2 : (⟨P (1, j x), hmemD (1, x)⟩ : W) = i (f (ρ₀ (j x))) := Subtype.ext e
    rw [h2, hr]

namespace Filling

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n} (F : Filling k M)

theorem form_eq_zero_of_mem_range_complement (hk : 3 ≤ k) (h : k + k = n + 1)
    (f : C(HandleSphere (k + 1), F.total)) (hf : F.IsEmbeddedSphere f) (x : F.homology)
    (hx : F.Carries f x) (y : Homology ℤ ((range f)ᶜ : Set F.total) k) :
    F.form x (Homology.map ℤ (Chains.inclusion ((range f)ᶜ : Set F.total)) k y) = 0 := by
  obtain ⟨w, -, hxw⟩ := hx
  let A : Set F.total := range f
  have hAc : IsCompact A := isCompact_range f.continuous
  have hdisj : Disjoint A (range F.boundary.toFun) := by
    refine Set.disjoint_left.2 fun a ha hb => ?_
    obtain ⟨s, rfl⟩ := ha
    exact (manifoldModel (n + 1)).disjoint_interior_boundary.le_bot
      ⟨hf.isInteriorPoint s, F.boundary.range_eq.le hb⟩
  have : Nonempty M.toCompactManifold := by
    obtain ⟨e⟩ := M.homotopyEquivSphere
    exact ⟨e.invFun ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  obtain ⟨H, h0, h1, hint, hAH⟩ :=
    OddSurgery.exists_push_into_interior_of_disjoint F.boundary A hAc hdisj
  have hinterior (z : F.total) (hz : z ∉ range F.boundary.toFun) :
      (manifoldModel (n + 1)).IsInteriorPoint z := by
    rcases (manifoldModel (n + 1)).isInteriorPoint_or_isBoundaryPoint z with h | h
    · exact h
    · exact absurd (F.boundary.range_eq.ge h) hz
  have hnotb (z : F.total) (hz : (manifoldModel (n + 1)).IsInteriorPoint z) :
      z ∉ range F.boundary.toFun := fun hb =>
    (manifoldModel (n + 1)).disjoint_interior_boundary.le_bot ⟨hz, F.boundary.range_eq.le hb⟩
  let X : Opens F.total := ⟨Aᶜ ∩ (manifoldModel (n + 1)).interior F.total,
    hAc.isClosed.isOpen_compl.inter ((manifoldModel (n + 1)).isOpen_interior (n := ∞) (by simp))⟩
  let ι : C(X, (Aᶜ : Set F.total)) := ⟨fun z => ⟨z.1, z.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let q : C((Aᶜ : Set F.total), X) := ⟨fun z => ⟨H (1, z.1), fun hc => z.2 ((hAH _ _).1 hc),
    hinterior _ (h1 _)⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have hιq : (ι.comp q).Homotopic (ContinuousMap.id (Aᶜ : Set F.total)) :=
    ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => ⟨H (p.1, p.2.1), fun hc => p.2.2 ((hAH _ _).1 hc)⟩
      continuous_toFun := (H.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun z => Subtype.ext (h0 z.1)
      map_one_left := fun _ => rfl }⟩
  have hy : y = Homology.map ℤ ι k (Homology.map ℤ q k y) := by
    rw [← LinearMap.comp_apply, ← Homology.map_comp, Homology.map_eq_of_homotopic ℤ hιq,
      Homology.map_id, LinearMap.id_apply]
  set y' := Homology.map ℤ q k y with hy'
  have hint' (z : X) : (manifoldModel (n + 1)).IsInteriorPoint z.1 := z.2.2
  have hXd : Disjoint (X : Set F.total) (range F.boundaryMap) :=
    Set.disjoint_left.2 fun z hz hb => hnotb z hz.2 hb
  obtain ⟨μ, hμ⟩ := exists_fundamentalFamily_open F.isFundamentalChain.relative X hXd
  have hcol := isCollaredManifold_empty_of_isInteriorPoint X hint'
  obtain ⟨D, hD⟩ := exists_relativeDuality ℤ hcol μ k k h
  obtain ⟨φ, hφ⟩ : ∃ φ : compactCocycles ℤ (∅ : Set X) k, compactClass ℤ φ = D.symm y' :=
    Submodule.Quotient.mk_surjective _ _
  obtain ⟨K, Φ, z, -, hΦ, hrel, hz, -⟩ := F.exists_related_of_family hk h μ
    (j := Chains.inclusion (X : Set F.total)) X.isOpen.isOpenEmbedding_subtypeVal hμ φ D hD
  have hzy : (singularComplex ℤ F.total).cycleClass z.1 z.2 =
      Homology.map ℤ (Chains.inclusion (Aᶜ : Set F.total)) k y := by
    refine hz.trans ((congrArg (fun a => Homology.map ℤ (Chains.inclusion (X : Set F.total)) k
      (D a)) hφ).trans ((congrArg (Homology.map ℤ (Chains.inclusion (X : Set F.total)) k)
        (D.apply_symm_apply _)).trans ?_))
    refine Eq.trans ?_ (congrArg (Homology.map ℤ (Chains.inclusion (Aᶜ : Set F.total)) k)
      hy.symm)
    exact LinearMap.congr_fun (Homology.map_comp ℤ ι (Chains.inclusion (Aᶜ : Set F.total)) k) y'
  obtain ⟨w₀, hw₀, hwc⟩ := (singularComplex ℤ (HandleSphere (k + 1))).exists_representative k w
  have hfw := (inducedMap ℤ f).maps_cycles hw₀
  have hxc : x = (singularComplex ℤ F.total).cycleClass _ hfw := by
    rw [← hxw, ← hwc]
    exact (inducedMap ℤ f).homologyMap_cycleClass hw₀
  have hform := F.form_of_related hk h hrel ⟨_, hfw⟩
  have h0' : Φ.1 (push ℤ f k w₀) = 0 := by
    refine hΦ _ (push_supportedIn ℤ f (A := univ) (fun s _ => ?_) k (mem_supportedIn_univ _))
    rintro ⟨p, -, hp⟩
    exact p.2.1 ⟨s, hp.symm⟩
  rw [F.form_swap hk h, ← hzy, hxc]
  exact (congrArg _ (hform.trans h0')).trans (mul_zero _)

theorem exists_lift_to_complement (hk : 3 ≤ k) (h : k + k = n + 1)
    (f : C(HandleSphere (k + 1), F.total)) (hf : F.IsEmbeddedSphere f) (x y : F.homology)
    (hx : F.Carries f x) (h0 : F.form x y = 0) :
    ∃ y' : Homology ℤ ((range f)ᶜ : Set F.total) k,
      Homology.map ℤ (Chains.inclusion ((range f)ᶜ : Set F.total)) k y' = y := by
  obtain ⟨w, hw, hxw⟩ := hx
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let A : Set F.total := range f
  have hAc : IsCompact A := isCompact_range f.continuous
  set O : Set F.total := (manifoldModel (n + 1)).interior F.total with hO
  have hOo : IsOpen O := (manifoldModel (n + 1)).isOpen_interior (n := ∞) (by simp)
  have hAO : A ⊆ O := by
    rintro _ ⟨s, rfl⟩
    exact hf.isInteriorPoint s
  obtain ⟨U, ρ, H, hUo, hAU, hH0, hH1⟩ :=
    exists_retraction_near_embedded_sphere F.total f hf.isEmbedding O hOo hAO
  obtain ⟨y₀, hy₀, rfl⟩ : ∃ (y₀ : Chains ℤ F.total (j + 1))
      (hy₀ : y₀ ∈ (singularComplex ℤ F.total).cycles (j + 1)),
      (singularComplex ℤ F.total).cycleClass y₀ hy₀ = y :=
    (singularComplex ℤ F.total).exists_representative (j + 1) y
  obtain ⟨φ, hφ⟩ := F.exists_related hk h ⟨y₀, hy₀⟩
  have hφc : coboundary ℤ (j + 1) φ.1 = 0 := LinearMap.mem_ker.1 φ.2.2
  have hφd (c : Chains ℤ F.total (j + 2)) : φ.1 (Chains.boundary ℤ (j + 1) c) = 0 :=
    LinearMap.congr_fun hφc c
  obtain ⟨w₀, hw₀, hwc⟩ : ∃ (w₀ : Chains ℤ (HandleSphere (j + 1 + 1)) (j + 1))
      (hw₀ : w₀ ∈ (singularComplex ℤ (HandleSphere (j + 1 + 1))).cycles (j + 1)),
      (singularComplex ℤ (HandleSphere (j + 1 + 1))).cycleClass w₀ hw₀ = w :=
    (singularComplex ℤ (HandleSphere (j + 1 + 1))).exists_representative (j + 1) w
  have hfw := (inducedMap ℤ f).maps_cycles hw₀
  have hxc : x = (singularComplex ℤ F.total).cycleClass _ hfw := by
    rw [← hxw, ← hwc]
    exact (inducedMap ℤ f).homologyMap_cycleClass hw₀
  have hφw : φ.1 (push ℤ f (j + 1) w₀) = 0 := by
    have h1 := F.form_of_related hk h hφ ⟨_, hfw⟩
    rw [← hxc, F.form_swap hk h, h0, mul_zero] at h1
    exact h1.symm
  have hφS (z : Chains ℤ (HandleSphere (j + 1 + 1)) (j + 1)) (hz : Chains.boundary ℤ j z = 0) :
      φ.1 (push ℤ f (j + 1) z) = 0 := by
    have hz' := ((singularComplex ℤ (HandleSphere (j + 1 + 1))).mem_cycles_succ j z).2 hz
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1
      (hw ▸ AddSubgroup.mem_top ((singularComplex ℤ (HandleSphere (j + 1 + 1))).cycleClass z hz'))
    have hmw : (singularComplex ℤ (HandleSphere (j + 1 + 1))).cycleClass z hz' =
        (singularComplex ℤ (HandleSphere (j + 1 + 1))).cycleClass (m • w₀) (zsmul_mem hw₀ m) := by
      rw [← hm, ← hwc]
      rfl
    obtain ⟨b, hb⟩ := ((singularComplex ℤ (HandleSphere (j + 1 + 1))).cycleClass_eq_iff hz' _).1 hmw
    let b₁ : Chains ℤ (HandleSphere (j + 1 + 1)) (j + 1 + 1) := b
    have e : z = m • w₀ + Chains.boundary ℤ (j + 1) b₁ := by
      have hb' : Chains.boundary ℤ (j + 1) b₁ = z - m • w₀ := hb
      rw [hb']
      abel
    rw [e, map_add, map_add, map_zsmul, map_zsmul, hφw, smul_zero, zero_add, push_boundary, hφd]
  have hS (i : ℕ) (h0i : 0 < i) (hi : i < j + 1) : Subsingleton (Homology ℤ (HandleSphere (j + 1 + 1)) i) := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact _root_.Novikov.HomotopySphere.subsingleton_homology_sphere j m (by omega)
  have : PathConnectedSpace (HandleSphere (j + 1 + 1)) := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
    (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < j + 1 + 1)) 0 zero_le_one)
  obtain ⟨χ, hχ⟩ := exists_cochain_of_vanishing_on_cycles ℤ (HandleSphere (j + 1 + 1)) j
    EvenSurgery.projective_homology_zero hS (φ.1 ∘ₗ push ℤ f (j + 1)) hφS
  let inclO : C(O, F.total) := ⟨Subtype.val, continuous_subtype_val⟩
  let h₀ : C(U, O) := ⟨fun z => H (0, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let h₁ : C(U, O) := ⟨fun z => H (1, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let T : ContinuousMap.Homotopy h₀ h₁ :=
    { toContinuousMap := H, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }
  let P := Prism.chainHomotopy ℤ T
  have hi₀ : inclO.comp h₀ = Chains.inclusion U := ContinuousMap.ext hH0
  have hi₁ : inclO.comp h₁ = f.comp ρ := ContinuousMap.ext hH1
  let Pj : Chains ℤ U j →ₗ[ℤ] Chains ℤ O (j + 1) := P.h j
  let Pj1 : Chains ℤ U (j + 1) →ₗ[ℤ] Chains ℤ O (j + 2) := P.h (j + 1)
  have hP (c : Chains ℤ U (j + 1)) : push ℤ h₀ (j + 1) c - push ℤ h₁ (j + 1) c =
      Chains.boundary ℤ (j + 1) (Pj1 c) + Pj (Chains.boundary ℤ j c) := by
    have e := P.comm_succ j c
    have e0 : (((Prism.realization T).chainMap (Prism.sliceChains ℤ 0)).f (j + 1)) c =
        push ℤ h₀ (j + 1) c :=
      congrArg (fun a => (a.f (j + 1)) c) (Prism.chainMap_zero ℤ T)
    have e1 : (((Prism.realization T).chainMap (Prism.sliceChains ℤ 1)).f (j + 1)) c =
        push ℤ h₁ (j + 1) c :=
      congrArg (fun a => (a.f (j + 1)) c) (Prism.chainMap_one ℤ T)
    exact (congrArg₂ (fun a b => a - b) e0 e1).symm.trans e
  let ψ : Chains ℤ U j →ₗ[ℤ] ℤ := χ ∘ₗ push ℤ ρ j + φ.1 ∘ₗ push ℤ inclO (j + 1) ∘ₗ Pj
  have hψ (c : Chains ℤ U (j + 1)) :
      ψ (Chains.boundary ℤ j c) = φ.1 (push ℤ (Chains.inclusion U) (j + 1) c) := by
    have e := congrArg (fun a => φ.1 (push ℤ inclO (j + 1) a)) (hP c)
    change φ.1 (push ℤ inclO (j + 1) (push ℤ h₀ (j + 1) c - push ℤ h₁ (j + 1) c)) =
      φ.1 (push ℤ inclO (j + 1) (Chains.boundary ℤ (j + 1) (Pj1 c) +
        Pj (Chains.boundary ℤ j c))) at e
    rw [map_sub, map_sub, map_add, map_add, push_boundary, hφd, zero_add, push_comp, push_comp,
      hi₀, hi₁, ← push_comp ℤ ρ f] at e
    change χ (push ℤ ρ j (Chains.boundary ℤ j c)) +
      φ.1 (push ℤ inclO (j + 1) (Pj (Chains.boundary ℤ j c))) = _
    rw [push_boundary, hχ, LinearMap.comp_apply, ← e]
    abel
  classical
  let ψ' : Chains ℤ F.total j →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ
    fun τ : SingularSimplex F.total j =>
      if hτ : ∀ t, τ t ∈ U then
        ψ (generator ⟨fun t => ⟨τ t, hτ t⟩, τ.continuous.subtype_mk _⟩) else 0
  have hψ' (c : Chains ℤ U j) : ψ' (push ℤ (Chains.inclusion U) j c) = ψ c := by
    refine LinearMap.congr_fun (show ψ' ∘ₗ push ℤ (Chains.inclusion U) j = ψ from
      Chains.hom_ext fun τ => ?_) c
    rw [LinearMap.comp_apply, push_generator]
    have hτ : ∀ t, ((Chains.inclusion U).comp τ) t ∈ U := fun t => (τ t).2
    change Finsupp.linearCombination ℤ _ (Finsupp.single ((Chains.inclusion U).comp τ) (1 : ℤ)) = _
    rw [Finsupp.linearCombination_single, one_smul, dite_eq_left hτ]
    rfl
  set φ' : Chains ℤ F.total (j + 1) →ₗ[ℤ] ℤ := φ.1 - coboundary ℤ j ψ' with hφ'
  have hφ'U : ∀ c ∈ supportedIn ℤ U (j + 1), φ' c = 0 := by
    intro c hc
    rw [← range_push_inclusion] at hc
    obtain ⟨c, rfl⟩ := hc
    change φ.1 (push ℤ (Chains.inclusion U) (j + 1) c) -
      ψ' (Chains.boundary ℤ j (push ℤ (Chains.inclusion U) (j + 1) c)) = 0
    rw [← push_boundary, hψ', hψ, sub_self]
  have hφ'c : coboundary ℤ (j + 1) φ' = 0 := by
    rw [hφ', map_sub, hφc, coboundary_coboundary, sub_zero]
  have hφ'm : φ' ∈ compactCocycles ℤ (∅ : Set F.total) (j + 1) :=
    ⟨by rw [compactCochains_empty]; exact Submodule.mem_top, LinearMap.mem_ker.2 hφ'c⟩
  have hclass : compactClass ℤ (⟨φ', hφ'm⟩ : compactCocycles ℤ (∅ : Set F.total) (j + 1)) =
      compactClass ℤ φ := by
    refine (Submodule.Quotient.eq _).2 ?_
    change φ' - φ.1 ∈
      (LefschetzDuality.compactCochains ℤ (∅ : Set F.total) j).map (coboundary ℤ j)
    rw [hφ', sub_sub_cancel_left]
    exact neg_mem ⟨ψ', by rw [compactCochains_empty]; exact Submodule.mem_top, rfl⟩
  have hrel := F.related_of_compactClass_eq h (φ' := ⟨φ', hφ'm⟩) hclass hφ
  obtain ⟨K, hKo, hAK, hKU⟩ := normal_exists_closure_subset hAc.isClosed hUo hAU
  set Kc : Set F.total := (closure K)ᶜ with hKc
  have hKco : IsOpen Kc := isClosed_closure.isOpen_compl
  have hUO : U ⊆ O := fun z hz => by
    have h2 := (H (0, ⟨z, hz⟩)).2
    rwa [hH0 ⟨z, hz⟩] at h2
  have hcover : Kc ∪ U = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ closure K
    · exact Or.inr (hKU hz)
    · exact Or.inl hz
  have hbK : range F.boundaryMap ⊆ Kc := by
    rintro _ ⟨m, rfl⟩ hc
    exact (manifoldModel (n + 1)).disjoint_interior_boundary.le_bot
      ⟨hUO (hKU hc), F.boundary.range_eq.le ⟨m, rfl⟩⟩
  have hz := F.isFundamentalChain.relative.boundary_mem
  obtain ⟨e, -, he⟩ := Excision.exists_small_representative (R := ℤ) (U := Kc) (V := U)
    (n := n + 1) hKco hUo F.chain (by
      change F.chain ∈ supportedIn ℤ (Kc ∪ U) (n + 1)
      rw [hcover]
      exact mem_supportedIn_univ _) (by
      refine (Subcomplex.projection_mem_cycles _).2 ?_
      change Chains.boundary ℤ n F.chain ∈ supportedIn ℤ Kc n ⊔ supportedIn ℤ U n
      exact Submodule.mem_sup_left (supportedComplex_mono hbK n hz))
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    (show F.chain - Chains.boundary ℤ (n + 1) e ∈
      supportedIn ℤ Kc (n + 1) ⊔ supportedIn ℤ U (n + 1) from he)
  rw [← range_push_inclusion] at ha
  obtain ⟨a₀, rfl⟩ := ha
  set v : Chains ℤ Kc (j + 1) := capAt ℤ (j + 1) (j + 1) (n + 1) h
    (φ'.comp (push ℤ (Chains.inclusion Kc) (j + 1))) a₀ with hv
  obtain ⟨b', hb'⟩ := exists_boundary_capAt_boundary (j + 1) (j + 1) (n + 1) h φ' hφ'c e
  have hcap : capAt ℤ (j + 1) (j + 1) (n + 1) h φ' F.chain =
      push ℤ (Chains.inclusion Kc) (j + 1) v + Chains.boundary ℤ (j + 1) b' := by
    have e' : F.chain = push ℤ (Chains.inclusion Kc) (n + 1) a₀ + b +
        Chains.boundary ℤ (n + 1) e := by
      rw [hab, sub_add_cancel]
    have hbz : capAt ℤ (j + 1) (j + 1) (n + 1) h φ' b = 0 :=
      cap_eq_zero U (j + 1) (j + 1) (n + 1) h φ' hφ'U b hb
    rw [e', map_add, map_add, hbz, add_zero, hb', cap_push]
  have cast (m : ℕ) (c : Chains ℤ F.total m) : intCast ℤ m c = c := Finsupp.ext fun _ => rfl
  obtain ⟨hyr, hcr, heq⟩ := hrel
  obtain ⟨w₁, hw₁⟩ := exists_boundary_of_relative_cycleClass_eq (range F.boundaryMap) j _ _
    hyr hcr heq
  rw [cast] at hw₁
  have hcapb : Chains.boundary ℤ j (capAt ℤ (j + 1) (j + 1) (n + 1) h φ' F.chain) ∈
      supportedIn ℤ (range F.boundaryMap) j := by
    have h2 := (supportedComplex ℤ (range F.boundaryMap)).projection_mem_cycles.1 hcr
    rw [cast] at h2
    exact h2
  set B : Set Kc := Subtype.val ⁻¹' range F.boundaryMap with hB
  have hvb : Chains.boundary ℤ j v ∈ supportedIn ℤ B j := by
    refine mem_supportedIn_of_push (Chains.inclusion Kc) Subtype.val_injective _ j _ ?_
    rw [push_boundary]
    have h2 : Chains.boundary ℤ j (Chains.boundary ℤ (j + 1) b') = 0 :=
      (singularComplex ℤ F.total).d_sq j b'
    have h3 : Chains.boundary ℤ j (push ℤ (Chains.inclusion Kc) (j + 1) v) =
        Chains.boundary ℤ j (capAt ℤ (j + 1) (j + 1) (n + 1) h φ' F.chain) := by
      rw [hcap, map_add, h2, add_zero]
    exact h3 ▸ hcapb
  have hbd (i : ℕ) (hi0 : 0 < i) (hin : i < n)
      (z : Chains ℤ F.total i) (hzs : z ∈ supportedIn ℤ (range F.boundaryMap) i)
      (hzc : z ∈ (singularComplex ℤ F.total).cycles i) :
      ∃ d ∈ supportedIn ℤ (range F.boundaryMap) (i + 1), Chains.boundary ℤ i d = z := by
    have := F.subsingleton_homology_boundary hi0 hin
    rw [← range_push_inclusion] at hzs
    obtain ⟨z₀, rfl⟩ := hzs
    have hz₀ : z₀ ∈ (singularComplex ℤ (range F.boundaryMap)).cycles i := by
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      refine ((singularComplex ℤ _).mem_cycles_succ m z₀).2 ?_
      change Chains.boundary ℤ m z₀ = 0
      refine injective_push ℤ (Chains.inclusion (range F.boundaryMap)) Subtype.val_injective m ?_
      rw [map_zero, push_boundary]
      exact ((singularComplex ℤ F.total).mem_cycles_succ m _).1 hzc
    obtain ⟨d, hd⟩ := ((singularComplex ℤ (range F.boundaryMap)).subsingleton_homology_iff i).1
      this hz₀
    refine ⟨_, push_inclusion_mem ℤ _ (show Chains ℤ (range F.boundaryMap) (i + 1) from d), ?_⟩
    rw [← push_boundary]
    exact congrArg _ hd
  have hdb : ∃ d ∈ supportedIn ℤ (range F.boundaryMap) (j + 1),
      Chains.boundary ℤ j d = push ℤ (Chains.inclusion Kc) j (Chains.boundary ℤ j v) := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    refine hbd (m + 1) m.succ_pos (by omega) _ ?_ ?_
    · exact push_supportedIn ℤ (Chains.inclusion Kc) (A := B) (fun z hz => hz) _ hvb
    · refine ((singularComplex ℤ F.total).mem_cycles_succ m _).2 ?_
      change Chains.boundary ℤ m (push ℤ (Chains.inclusion Kc) (m + 1)
        (Chains.boundary ℤ (m + 1) v)) = 0
      rw [← push_boundary]
      have h4 : Chains.boundary ℤ m (Chains.boundary ℤ (m + 1) v) = 0 :=
        (singularComplex ℤ Kc).d_sq m v
      rw [h4, map_zero]
  obtain ⟨d, hd, hdd⟩ := hdb
  rw [← range_push_inclusion] at hd
  obtain ⟨d₀, hd₀⟩ := hd
  let ιB : C(range F.boundaryMap, Kc) := ⟨fun z => ⟨z.1, hbK z.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  set v' : Chains ℤ Kc (j + 1) := v - push ℤ ιB (j + 1) d₀ with hv'
  have hιB : push ℤ (Chains.inclusion Kc) (j + 1) (push ℤ ιB (j + 1) d₀) = d := by
    rw [push_comp]
    exact hd₀
  have hv'c : Chains.boundary ℤ j v' = 0 := by
    refine injective_push ℤ (Chains.inclusion Kc) Subtype.val_injective j ?_
    rw [map_zero, hv', map_sub, map_sub, push_boundary ℤ _ _ (push ℤ ιB (j + 1) d₀), hιB, hdd,
      sub_self]
  set t : Chains ℤ F.total (j + 1) := y₀ - push ℤ (Chains.inclusion Kc) (j + 1) v' -
    Chains.boundary ℤ (j + 1) (w₁ + b') with ht
  have hts : t ∈ supportedIn ℤ (range F.boundaryMap) (j + 1) := by
    have e' : t = (y₀ - capAt ℤ (j + 1) (j + 1) (n + 1) h φ' F.chain -
        Chains.boundary ℤ (j + 1) w₁) + d := by
      rw [ht, hv', map_sub, hιB, hcap, map_add]
      abel
    rw [e']
    exact add_mem hw₁ (hd₀ ▸ push_inclusion_mem ℤ _ d₀)
  have htc : t ∈ (singularComplex ℤ F.total).cycles (j + 1) := by
    refine ((singularComplex ℤ F.total).mem_cycles_succ j t).2 ?_
    change Chains.boundary ℤ j t = 0
    have h5 : Chains.boundary ℤ j y₀ = 0 := ((singularComplex ℤ F.total).mem_cycles_succ j _).1 hy₀
    have h6 : Chains.boundary ℤ j (Chains.boundary ℤ (j + 1) (w₁ + b')) = 0 :=
      (singularComplex ℤ F.total).d_sq j (w₁ + b')
    rw [ht, map_sub, map_sub, h5, ← push_boundary, hv'c, map_zero, h6, sub_zero, sub_zero]
  obtain ⟨s, -, hs⟩ := hbd (j + 1) j.succ_pos (by omega) t hts htc
  have hv'cyc : v' ∈ (singularComplex ℤ Kc).cycles (j + 1) :=
    ((singularComplex ℤ Kc).mem_cycles_succ j v').2 hv'c
  let κ : C(Kc, (Aᶜ : Set F.total)) := ⟨fun z => ⟨z.1, fun hz => z.2 (subset_closure (hAK hz))⟩,
    continuous_subtype_val.subtype_mk _⟩
  refine ⟨Homology.map ℤ κ (j + 1) ((singularComplex ℤ Kc).cycleClass v' hv'cyc), ?_⟩
  rw [← LinearMap.comp_apply, ← Homology.map_comp]
  have hcyc := (inducedMap ℤ (Chains.inclusion Kc)).maps_cycles hv'cyc
  refine ((inducedMap ℤ (Chains.inclusion Kc)).homologyMap_cycleClass hv'cyc).trans ?_
  refine (((singularComplex ℤ F.total).cycleClass_eq_iff hy₀ hcyc).2
    ⟨w₁ + b' + s, ?_⟩).symm
  change Chains.boundary ℤ (j + 1) (w₁ + b' + s) =
    y₀ - push ℤ (Chains.inclusion Kc) (j + 1) v'
  rw [map_add, hs, ht]
  abel

end Filling

end Novikov.HomotopySphere.EvenSurgery
