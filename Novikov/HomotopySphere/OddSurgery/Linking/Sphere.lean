module

public import Novikov.HomotopySphere.OddSurgery.SphereHomology
public import Novikov.HomotopySphere.OddSurgery.Linking.Twist
public import Novikov.HomotopySphere.EvenSurgery.Orthogonality
public import Novikov.LocalReflection

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.HomotopySphere.OddSurgery

open SmoothCobordism (HandleSphere)

universe u v

section Boundary

variable {X : Type u} {N : Type v} [TopologicalSpace X] [TopologicalSpace N] (f : C(N, X))
  {U : Set X} (hU : IsOpen U) (hf : IsOpenEmbedding f) (hc : range f ∪ U = univ)

def excisionEquiv (n : ℕ) :
    (pairComplex (f ⁻¹' U)).Homology n ≃ₗ[ℤ] (pairComplex U).Homology n :=
  LinearEquiv.ofBijective ((excisionMap f (U := U)).homologyMap n)
    (Relative.excision ℤ f hU hf hc n)

def subspaceEquiv (A : Set X) (n : ℕ) :
    Homology ℤ A n ≃ₗ[ℤ] (supportedComplex ℤ A).complex.Homology n :=
  LinearEquiv.ofBijective ((subspaceMap ℤ A).homologyMap n) (quasiIso_subspaceMap ℤ A n)

def mvBoundary (n : ℕ) : Homology ℤ X (n + 1) →ₗ[ℤ] Homology ℤ (f ⁻¹' U : Set N) n :=
  (LinearEquiv.ofBijective ((subspaceMap ℤ (f ⁻¹' U)).homologyMap n)
      (quasiIso_subspaceMap ℤ (f ⁻¹' U) n)).symm.toLinearMap ∘ₗ
    (supportedComplex ℤ (f ⁻¹' U)).shortExact.connecting n ∘ₗ
    (excisionEquiv f hU hf hc (n + 1)).symm.toLinearMap ∘ₗ
    (supportedComplex ℤ U).projection.homologyMap (n + 1)

lemma subspace_mvBoundary (n : ℕ) (z : Homology ℤ X (n + 1)) :
    (subspaceMap ℤ (f ⁻¹' U)).homologyMap n (mvBoundary f hU hf hc n z) =
      (supportedComplex ℤ (f ⁻¹' U)).shortExact.connecting n
        ((excisionEquiv f hU hf hc (n + 1)).symm
          ((supportedComplex ℤ U).projection.homologyMap (n + 1) z)) :=
  (LinearEquiv.ofBijective ((subspaceMap ℤ (f ⁻¹' U)).homologyMap n)
    (quasiIso_subspaceMap ℤ (f ⁻¹' U) n)).apply_symm_apply _

lemma inclusion_eq_zero_iff_exists_connecting (A : Set X) (n : ℕ) (a : Homology ℤ A n) :
    homologyHom (Chains.inclusion A) n a = 0 ↔
      ∃ w, (supportedComplex ℤ A).shortExact.connecting n w =
        (subspaceMap ℤ A).homologyMap n a := by
  rw [← subspace_comp_inclusion]
  exact (supportedComplex ℤ A).shortExact.exact_left n _

lemma inclusion_mvBoundary (n : ℕ) (z : Homology ℤ X (n + 1)) :
    homologyHom (Chains.inclusion (f ⁻¹' U)) n (mvBoundary f hU hf hc n z) = 0 := by
  rw [← subspace_comp_inclusion, subspace_mvBoundary]
  exact ((supportedComplex ℤ (f ⁻¹' U)).shortExact.exact_left n _).2 ⟨_, rfl⟩

lemma exists_of_mvBoundary_eq_zero (n : ℕ) (z : Homology ℤ X (n + 1))
    (h : mvBoundary f hU hf hc n z = 0) :
    ∃ (t : Homology ℤ N (n + 1)) (b : Homology ℤ U (n + 1)),
      z = homologyHom f (n + 1) t + homologyHom (Chains.inclusion U) (n + 1) b := by
  set w := (excisionEquiv f hU hf hc (n + 1)).symm
    ((supportedComplex ℤ U).projection.homologyMap (n + 1) z) with hw
  have h0 : (supportedComplex ℤ (f ⁻¹' U)).shortExact.connecting n w = 0 := by
    rw [hw, ← subspace_mvBoundary, h, map_zero]
  obtain ⟨t, ht⟩ := ((supportedComplex ℤ (f ⁻¹' U)).shortExact.exact_right n w).1 h0
  refine ⟨t, ?_⟩
  have e : (supportedComplex ℤ U).projection.homologyMap (n + 1)
      (z - homologyHom f (n + 1) t) = 0 := by
    have hn : (supportedComplex ℤ U).projection.homologyMap (n + 1)
        (homologyHom f (n + 1) t) = (excisionMap f (U := U)).homologyMap (n + 1)
          ((supportedComplex ℤ (f ⁻¹' U)).projection.homologyMap (n + 1) t) := by
      change ((supportedComplex ℤ U).projection.homologyMap (n + 1))
        ((inducedMap ℤ f).homologyMap (n + 1) t) = _
      rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, ← LinearMap.comp_apply
        ((excisionMap f (U := U)).homologyMap (n + 1)), ← ChainMap.homologyMap_comp]
      rfl
    have ht' : (supportedComplex ℤ (f ⁻¹' U)).projection.homologyMap (n + 1) t = w := ht
    rw [map_sub, hn, ht', sub_eq_zero]
    exact ((excisionEquiv f hU hf hc (n + 1)).apply_symm_apply _).symm
  obtain ⟨b, hb⟩ := (exact_inclusion_projection U (n + 1) _).1 e
  exact ⟨b, by rw [hb, add_sub_cancel]⟩

lemma exists_mvBoundary_of_injective (n : ℕ)
    (hinj : Injective (homologyHom (Chains.inclusion U) n))
    (a : Homology ℤ (f ⁻¹' U : Set N) n)
    (ha : homologyHom (Chains.inclusion (f ⁻¹' U)) n a = 0) :
    ∃ z, mvBoundary f hU hf hc n z = a := by
  obtain ⟨w, hw⟩ := (inclusion_eq_zero_iff_exists_connecting _ n a).1 ha
  set y := excisionEquiv f hU hf hc (n + 1) w with hy
  have h1 := excisionMap_connecting f U n w a hw.symm
  have h2 : homologyHom (f.restrictPreimage U) n a = 0 := by
    refine hinj ?_
    rw [map_zero, ← subspace_comp_inclusion, ← h1]
    exact ((supportedComplex ℤ U).shortExact.exact_left n _).2 ⟨_, rfl⟩
  have h3 : (supportedComplex ℤ U).shortExact.connecting n y = 0 :=
    h1.trans (by rw [h2, map_zero])
  obtain ⟨z, hz⟩ := ((supportedComplex ℤ U).shortExact.exact_right n y).1 h3
  refine ⟨z, (quasiIso_subspaceMap ℤ (f ⁻¹' U) n).1 ?_⟩
  have hz' : (supportedComplex ℤ U).projection.homologyMap (n + 1) z = y := hz
  rw [subspace_mvBoundary, hz', hy, LinearEquiv.symm_apply_apply, hw]

include hU hf hc in
lemma exists_eq_boundary_of_inclusion_eq_zero (n : ℕ) (x : Homology ℤ U n)
    (hx : homologyHom (Chains.inclusion U) n x = 0) :
    ∃ a : Homology ℤ (f ⁻¹' U : Set N) n,
      homologyHom (Chains.inclusion (f ⁻¹' U)) n a = 0 ∧
        homologyHom (f.restrictPreimage U) n a = x := by
  obtain ⟨y, hy⟩ := (inclusion_eq_zero_iff_exists_connecting U n x).1 hx
  obtain ⟨w, rfl⟩ := (excisionEquiv f hU hf hc (n + 1)).surjective y
  obtain ⟨a, ha⟩ := subspace_surjective (f ⁻¹' U) n
    ((supportedComplex ℤ (f ⁻¹' U)).shortExact.connecting n w)
  refine ⟨a, (inclusion_eq_zero_iff_exists_connecting _ n a).2 ⟨w, ha.symm⟩, ?_⟩
  exact (quasiIso_subspaceMap ℤ U n).1 ((excisionMap_connecting f U n w a ha).symm.trans hy)

end Boundary

lemma mvBoundary_natural {X N X' N' : Type} [TopologicalSpace X] [TopologicalSpace N]
    [TopologicalSpace X'] [TopologicalSpace N'] (f : C(N, X)) {U : Set X} (hU : IsOpen U)
    (hf : IsOpenEmbedding f) (hc : range f ∪ U = univ) (f' : C(N', X')) {U' : Set X'}
    (hU' : IsOpen U') (hf' : IsOpenEmbedding f') (hc' : range f' ∪ U' = univ) (g : C(X, X'))
    (h : C(N, N')) (hgh : g.comp f = f'.comp h) (hg : MapsTo g U U')
    (hh : C((f ⁻¹' U : Set N), (f' ⁻¹' U' : Set N')))
    (hhv : (Chains.inclusion (f' ⁻¹' U')).comp hh = h.comp (Chains.inclusion (f ⁻¹' U)))
    (n : ℕ) (z : Homology ℤ X (n + 1)) :
    mvBoundary f' hU' hf' hc' n (homologyHom g (n + 1) z) =
      homologyHom hh n (mvBoundary f hU hf hc n z) := by
  have hhm : MapsTo h (f ⁻¹' U) (f' ⁻¹' U') := fun x hx => by
    have e : f' (h x) = g (f x) := (DFunLike.congr_fun hgh x).symm
    change f' (h x) ∈ U'
    rw [e]
    exact hg hx
  let q := Relative.inducedMap ℤ (f ⁻¹' U) (f' ⁻¹' U') h hhm
  let r := Relative.inducedMap ℤ U U' g hg
  have hq : r.comp (excisionMap f (U := U)) = (excisionMap f' (U := U')).comp q := by
    have e : (inducedMap ℤ g).comp (inducedMap ℤ f) =
        (inducedMap ℤ f').comp (inducedMap ℤ h) := by
      rw [← inducedMap_comp, ← inducedMap_comp, hgh]
    refine ChainMap.ext (funext fun m => ?_)
    refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
    exact congrArg (Submodule.Quotient.mk (p := (supportedComplex ℤ U').chains m))
      (LinearMap.congr_fun (congrFun (congrArg ChainMap.f e) m) c)
  set w := (excisionEquiv f hU hf hc (n + 1)).symm
    ((supportedComplex ℤ U).projection.homologyMap (n + 1) z) with hw
  have h1 : (excisionEquiv f' hU' hf' hc' (n + 1)).symm
      ((supportedComplex ℤ U').projection.homologyMap (n + 1) (homologyHom g (n + 1) z)) =
      q.homologyMap (n + 1) w := by
    rw [LinearEquiv.symm_apply_eq]
    change _ = (excisionMap f' (U := U')).homologyMap (n + 1) (q.homologyMap (n + 1) w)
    have h2 : (supportedComplex ℤ U').projection.homologyMap (n + 1)
        (homologyHom g (n + 1) z) =
        r.homologyMap (n + 1) ((supportedComplex ℤ U).projection.homologyMap (n + 1) z) := by
      change ((supportedComplex ℤ U').projection.homologyMap (n + 1))
        ((inducedMap ℤ g).homologyMap (n + 1) z) = _
      rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp,
        ← LinearMap.comp_apply (r.homologyMap (n + 1)), ← ChainMap.homologyMap_comp]
      rfl
    have h3 : (supportedComplex ℤ U).projection.homologyMap (n + 1) z =
        (excisionMap f (U := U)).homologyMap (n + 1) w :=
      ((excisionEquiv f hU hf hc (n + 1)).apply_symm_apply _).symm
    rw [h2, h3, ← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, hq,
      ChainMap.homologyMap_comp, LinearMap.comp_apply]
  refine (quasiIso_subspaceMap ℤ (f' ⁻¹' U') n).1 ?_
  rw [subspace_mvBoundary, h1]
  have h4 := LinearMap.congr_fun ((supportedComplex ℤ (f ⁻¹' U)).shortExact.connecting_natural
    (supportedComplex ℤ (f' ⁻¹' U')).shortExact
    (a := Subcomplex.restrictMap (A := supportedComplex ℤ (f ⁻¹' U))
      (F := supportedComplex ℤ (f' ⁻¹' U')) (f := inducedMap ℤ h) (push_supportedIn ℤ h hhm))
    (b := inducedMap ℤ h) (c := q)
    (Subcomplex.inclusion_restrictMap _) (Subcomplex.projection_quotientMap _) n) w
  refine h4.trans ?_
  have e2 : (Subcomplex.restrictMap (A := supportedComplex ℤ (f ⁻¹' U))
      (F := supportedComplex ℤ (f' ⁻¹' U')) (f := inducedMap ℤ h)
      (push_supportedIn ℤ h hhm)).comp (subspaceMap ℤ (f ⁻¹' U)) =
      (subspaceMap ℤ (f' ⁻¹' U')).comp (inducedMap ℤ hh) := by
    refine ChainMap.ext (funext fun m => LinearMap.ext fun c => Subtype.ext ?_)
    exact (push_comp ℤ (Chains.inclusion (f ⁻¹' U)) h m c).trans
      ((congrArg (fun k => push ℤ k m c) hhv.symm).trans
        (push_comp ℤ hh (Chains.inclusion (f' ⁻¹' U')) m c).symm)
  rw [LinearMap.comp_apply, ← subspace_mvBoundary, ← LinearMap.comp_apply,
    ← ChainMap.homologyMap_comp, e2, ChainMap.homologyMap_comp]
  rfl

lemma homologyHom_zero_of_joined {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f g : C(Y, Z)) (h : ∀ y, Joined (f y) (g y)) (z : Homology ℤ Y 0) :
    homologyHom f 0 z = homologyHom g 0 z := by
  obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ Y).exists_representative 0 z
  have key : ∀ c : Chains ℤ Y 0, ∃ e : Chains ℤ Z 1,
      Chains.boundary ℤ 0 e = push ℤ g 0 c - push ℤ f 0 c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, map_zero, map_zero, sub_zero]⟩
    | add a b ha hb =>
      obtain ⟨ea, ha⟩ := ha
      obtain ⟨eb, hb⟩ := hb
      refine ⟨ea + eb, ?_⟩
      rw [map_add, ha, hb, map_add, map_add]
      abel
    | single s a =>
      obtain ⟨γ⟩ := h (s (vertex 0))
      let t : C(Simplex 1, unitInterval) :=
        ⟨fun x => ⟨x 1, x.2.1 1, by
          have h2 : x 0 + x 1 = 1 := (Fin.sum_univ_two _).symm.trans x.2.2
          have h3 : 0 ≤ x 0 := x.2.1 0
          linarith⟩, by
          exact ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩
      let g1 : SingularSimplex Z 1 := γ.toContinuousMap.comp t
      refine ⟨a • generator g1, ?_⟩
      have e : (Finsupp.single s a : Chains ℤ Y 0) = a • generator s := by simp [generator]
      have hvertex (x : Simplex 0) : x = vertex 0 := by
        refine Subtype.ext (funext fun i => ?_)
        have h2 : x 0 = 1 := (Fin.sum_univ_one _).symm.trans x.2.2
        rw [show i = 0 from Fin.fin_one_eq_zero i]
        change x 0 = Pi.single (M := fun _ : Fin 1 => ℝ) 0 1 0
        rw [h2, Pi.single_eq_same]
      have h0 : g1.comp (facet (0 : Fin 2)) = g.comp s := by
        refine ContinuousMap.ext fun x => ?_
        have hx : x = vertex 0 := hvertex x
        have : t (facet (0 : Fin 2) x) = 1 := by
          refine Subtype.ext ?_
          change (facet (0 : Fin 2) x) 1 = 1
          rw [hx, facet_vertex, show Fin.succAbove (0 : Fin 2) 0 = 1 from rfl]
          exact Pi.single_eq_same (M := fun _ : Fin 2 => ℝ) 1 1
        change γ (t (facet 0 x)) = g (s x)
        rw [this, γ.target, hx]
      have h1 : g1.comp (facet (1 : Fin 2)) = f.comp s := by
        refine ContinuousMap.ext fun x => ?_
        have hx : x = vertex 0 := hvertex x
        have : t (facet (1 : Fin 2) x) = 0 := by
          refine Subtype.ext ?_
          change (facet (1 : Fin 2) x) 1 = 0
          rw [hx, facet_vertex, show Fin.succAbove (1 : Fin 2) 0 = 0 from rfl]
          exact Pi.single_eq_of_ne (M := fun _ : Fin 2 => ℝ) (one_ne_zero' (Fin 2)) 1
        change γ (t (facet 1 x)) = f (s x)
        rw [this, γ.source, hx]
      rw [e, map_smul, boundary_generator, map_smul, map_smul, push_generator, push_generator,
        Fin.sum_univ_two, h0, h1, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
        neg_one_smul, ← sub_eq_add_neg, smul_sub]
  obtain ⟨e, he⟩ := key c
  change (singularComplex ℤ Z).cycleClass (push ℤ f 0 c) _ =
    (singularComplex ℤ Z).cycleClass (push ℤ g 0 c) _
  refine (((singularComplex ℤ Z).cycleClass_eq_iff
    ((inducedMap ℤ f).maps_cycles hc) ((inducedMap ℤ g).maps_cycles hc)).2 ⟨-e, ?_⟩)
  change Chains.boundary ℤ 0 (-e) = push ℤ f 0 c - push ℤ g 0 c
  rw [map_neg, he, neg_sub]

lemma homologyHom_const {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (z0 : Z) (n : ℕ)
    (a : Homology ℤ Y (n + 1)) : homologyHom (ContinuousMap.const Y z0) (n + 1) a = 0 := by
  rw [show ContinuousMap.const Y z0 = (ContinuousMap.const PUnit.{1} z0).comp
      (ContinuousMap.const Y PUnit.unit) from rfl, ← homologyHom_comp_apply]
  have : Subsingleton (Homology ℤ PUnit.{1} (n + 1)) := subsingleton_of_contractible ℤ n
  rw [Subsingleton.elim (homologyHom (ContinuousMap.const Y PUnit.unit) (n + 1) a) 0, map_zero]

lemma homologyHom_injective_of_contractible {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [ContractibleSpace Y] (f : C(Y, Z)) (n : ℕ) :
    Injective (homologyHom f n) := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  cases n with
  | zero =>
    let r : C(PUnit.{1}, Y) := ContinuousMap.const _ y
    let c : C(Z, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
    have h : (r.comp (c.comp f)).Homotopic (ContinuousMap.id Y) := hy.symm
    refine Function.Injective.of_comp (f := homologyHom c 0) ?_
    have e : ⇑(homologyHom c 0) ∘ ⇑(homologyHom f 0) = ⇑(homologyHom (c.comp f) 0) :=
      funext fun a => homologyHom_comp_apply c f 0 a
    rw [e]
    exact injective_of_retraction _ r h 0
  | succ n =>
    have : Subsingleton (Homology ℤ Y (n + 1)) := subsingleton_of_contractible ℤ n
    exact Function.injective_of_subsingleton _

theorem homology_prod_sphere_eq_zero (n : ℕ) :
    ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
      (z : Homology ℤ (X × HandleSphere (n + 1)) n),
      homologyHom ⟨Prod.snd, continuous_snd⟩ n z = 0 →
      (0 < n → homologyHom (prodFst X (HandleSphere (n + 1))) n z = 0) → z = 0 := by
  induction n with
  | zero =>
    intro X _ _ z h2 _
    obtain ⟨x0⟩ := (inferInstance : Nonempty X)
    let ι : C(HandleSphere 1, X × HandleSphere 1) :=
      (ContinuousMap.const _ x0).prodMk (ContinuousMap.id _)
    have h := homologyHom_zero_of_joined (ContinuousMap.id (X × HandleSphere 1))
      (ι.comp ⟨Prod.snd, continuous_snd⟩)
      (fun p => ⟨(PathConnectedSpace.somePath p.1 x0).prod (Path.refl p.2)⟩) z
    rw [homologyHom_id_apply, ← homologyHom_comp_apply, h2, map_zero] at h
    exact h
  | succ n ih =>
    intro X _ _ z h2 h1'
    have h1 := h1' n.succ_pos
    clear h1'
    obtain ⟨x0⟩ := (inferInstance : Nonempty X)
    let S := HandleSphere (n + 2)
    let north : S := pole (n + 1)
    let U : Set (X × S) := univ ×ˢ capSet north
    let B := capSet (-north)
    let val : C(B, S) := ⟨Subtype.val, continuous_subtype_val⟩
    let f : C(X × B, X × S) := (ContinuousMap.id X).prodMap val
    have hU : IsOpen U := isOpen_univ.prod isOpen_compl_singleton
    have hf : IsOpenEmbedding f :=
      IsOpenEmbedding.id.prodMap (isOpen_compl_singleton.isOpenEmbedding_subtypeVal)
    have hn : north ≠ -north := pole_ne_neg (n + 1)
    have hcover : range f ∪ U = univ := by
      refine eq_univ_of_forall fun p => ?_
      by_cases h : p.2 = north
      · exact Or.inl ⟨(p.1, ⟨p.2, h ▸ hn⟩), rfl⟩
      · exact Or.inr ⟨mem_univ _, h⟩
    let U0 : Set S := capSet north
    have hU0 : IsOpen U0 := isOpen_compl_singleton
    have hf0 : IsOpenEmbedding val := isOpen_compl_singleton.isOpenEmbedding_subtypeVal
    have hcover0 : range val ∪ U0 = univ := by
      refine eq_univ_of_forall fun p => ?_
      by_cases h : p = north
      · exact Or.inl ⟨⟨p, h ▸ hn⟩, rfl⟩
      · exact Or.inr h
    have : ContractibleSpace B := contractible_capSet _
    have : ContractibleSpace U0 := contractible_capSet _
    let P0 : Set B := val ⁻¹' U0
    let P : Set (X × B) := f ⁻¹' U
    let band : C(bandSet (n + 1), B) :=
      ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    let e0 : C(bandSet (n + 1), P0) :=
      ⟨fun x => ⟨band x, x.2.1⟩, band.continuous.subtype_mk _⟩
    let e0' : C(P0, bandSet (n + 1)) :=
      ⟨fun w => ⟨w.1.1, w.2, w.1.2⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    let p0 : C(P0, HandleSphere (n + 1)) := (bandNormalize (n + 1)).comp e0'
    let q0 : C(HandleSphere (n + 1), P0) := e0.comp (equator (n + 1))
    let τP : C(P, P0) := ⟨fun w => ⟨w.1.2, w.2.2⟩,
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
    let ρP : C(P, X) := ⟨fun w => w.1.1, by fun_prop⟩
    let p : C(P, X × HandleSphere (n + 1)) := ρP.prodMk (p0.comp τP)
    let q : C(X × HandleSphere (n + 1), P) :=
      ⟨fun w => ⟨(w.1, (q0 w.2).1), ⟨mem_univ _, (q0 w.2).2⟩⟩,
        (continuous_fst.prodMk (continuous_subtype_val.comp
          (q0.continuous.comp continuous_snd))).subtype_mk _⟩
    have hqp0 : (q0.comp p0).Homotopic (ContinuousMap.id P0) := by
      have h := (ContinuousMap.Homotopic.refl e0).comp
        ((equator_bandNormalize (n + 1)).comp (ContinuousMap.Homotopic.refl e0'))
      exact h
    have hqp : (q.comp p).Homotopic (ContinuousMap.id P) := by
      let pair : C(X × P0, P) := ⟨fun w => ⟨(w.1, w.2.1), ⟨mem_univ _, w.2.2⟩⟩,
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
      have h := (ContinuousMap.Homotopic.refl pair).comp
        ((ContinuousMap.Homotopic.refl ρP).prodMk
          (hqp0.comp (ContinuousMap.Homotopic.refl τP)))
      exact h
    set d := mvBoundary f hU hf hcover n z with hd
    have hincl : homologyHom (Chains.inclusion P) n d = 0 :=
      inclusion_mvBoundary f hU hf hcover n z
    set τ' := homologyHom (p0.comp τP) n d with hτ'
    have hτB : homologyHom (Chains.inclusion P0) n (homologyHom q0 n τ') = 0 := by
      have e1 : homologyHom q0 n τ' = homologyHom τP n d := by
        rw [hτ', ← homologyHom_comp_apply p0 τP, homologyHom_comp_apply,
          homologyHom_congr hqp0, homologyHom_id_apply]
      rw [e1, homologyHom_comp_apply,
        show (Chains.inclusion P0).comp τP =
          (⟨Prod.snd, continuous_snd⟩ : C(X × B, B)).comp (Chains.inclusion P) from rfl,
        ← homologyHom_comp_apply, hincl, map_zero]
    obtain ⟨τ, hτ⟩ := exists_mvBoundary_of_injective val hU0 hf0 hcover0 n
      (homologyHom_injective_of_contractible _ n) _ hτB
    have hpq0 : (p0.comp q0).Homotopic (ContinuousMap.id _) := by
      have h : p0.comp q0 = ContinuousMap.id _ :=
        ContinuousMap.ext fun s => by
          change bandNormalize (n + 1) (equator (n + 1) s) = s
          refine Subtype.ext ?_
          change ‖tailMap (n + 1) (consMap (n + 1) (0, s.1))‖⁻¹ •
            tailMap (n + 1) (consMap (n + 1) (0, s.1)) = s.1
          rw [tail_consMap, norm_sphere, inv_one, one_smul]
      rw [h]
    have hτ0 : homologyHom p0 n (mvBoundary val hU0 hf0 hcover0 n τ) = τ' := by
      rw [hτ, homologyHom_comp_apply, homologyHom_congr hpq0, homologyHom_id_apply]
    let ι : C(S, X × S) := (ContinuousMap.const _ x0).prodMk (ContinuousMap.id _)
    let ιB : C(B, X × B) := (ContinuousMap.const _ x0).prodMk (ContinuousMap.id _)
    let ιP : C(P0, P) := ⟨fun w => ⟨(x0, w.1), ⟨mem_univ _, w.2⟩⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
    have hnat := mvBoundary_natural val hU0 hf0 hcover0 f hU hf hcover ι ιB rfl
      (show MapsTo ι U0 U from fun _ hy => ⟨mem_univ _, hy⟩) ιP rfl n τ
    have hz' : mvBoundary f hU hf hcover n (z - homologyHom ι (n + 1) τ) = 0 := by
      have hpd : homologyHom p n d = homologyHom p n
          (homologyHom ιP n (mvBoundary val hU0 hf0 hcover0 n τ)) := by
        let j2 : C(HandleSphere (n + 1), X × HandleSphere (n + 1)) :=
          (ContinuousMap.const _ x0).prodMk (ContinuousMap.id _)
        have hR : homologyHom p n (homologyHom ιP n (mvBoundary val hU0 hf0 hcover0 n τ)) =
            homologyHom j2 n τ' := by
          rw [homologyHom_comp_apply, show p.comp ιP = j2.comp p0 from rfl,
            ← homologyHom_comp_apply, hτ0]
        have hL : homologyHom p n d = homologyHom j2 n τ' := by
          rw [← sub_eq_zero]
          refine ih X _ ?_ fun hpos => ?_
          · rw [map_sub, homologyHom_comp_apply, homologyHom_comp_apply,
              show (⟨Prod.snd, continuous_snd⟩ : C(X × HandleSphere (n + 1), HandleSphere (n + 1))).comp p =
                p0.comp τP from rfl,
              show (⟨Prod.snd, continuous_snd⟩ : C(X × HandleSphere (n + 1), HandleSphere (n + 1))).comp j2 =
                ContinuousMap.id _ from rfl, homologyHom_id_apply, ← hτ', sub_self]
          · rw [map_sub, homologyHom_comp_apply, homologyHom_comp_apply,
              show (prodFst X (HandleSphere (n + 1))).comp p =
                (⟨Prod.fst, continuous_fst⟩ : C(X × B, X)).comp (Chains.inclusion P) from rfl,
              show (prodFst X (HandleSphere (n + 1))).comp j2 =
                ContinuousMap.const _ x0 from rfl, ← homologyHom_comp_apply, hincl, map_zero,
              zero_sub, neg_eq_zero]
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            exact homologyHom_const x0 m τ'
        rw [hL, hR]
      have hinj := injective_of_retraction p q hqp n
      rw [map_sub, hnat, sub_eq_zero, ← hd]
      exact hinj hpd
    obtain ⟨t, b, htb⟩ := exists_of_mvBoundary_eq_zero f hU hf hcover n _ hz'
    obtain ⟨north', hn'⟩ : ∃ s : S, s = -north := ⟨_, rfl⟩
    let slice : C(X, X × S) := (ContinuousMap.id X).prodMk (ContinuousMap.const X north')
    have hSpc : PathConnectedSpace S := by
      refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n + 2)
    have hslice (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] (g : C(X × Y, X × S))
        (g2 : C(Y, S)) (hg : g = (ContinuousMap.id X).prodMap g2) :
        g.Homotopic (slice.comp (prodFst X Y)) := by
      obtain ⟨y, hy⟩ := id_nullhomotopic Y
      have h3 : g2.Homotopic (ContinuousMap.const Y north') := by
        have h4 : g2.Homotopic (ContinuousMap.const Y (g2 y)) :=
          (ContinuousMap.Homotopic.refl g2).comp hy
        refine h4.trans ?_
        obtain ⟨γ⟩ := PathConnectedSpace.joined (g2 y) north'
        exact ⟨{ toFun := fun w => γ w.1
                 continuous_toFun := γ.continuous.comp continuous_fst
                 map_zero_left := fun _ => γ.source
                 map_one_left := fun _ => γ.target }⟩
      rw [hg]
      exact (ContinuousMap.Homotopic.refl (ContinuousMap.id X)).prodMap h3
    let inclU : C(X × U0, X × S) := (ContinuousMap.id X).prodMap
      ⟨Subtype.val, continuous_subtype_val⟩
    let split : C(U, X × U0) := ⟨fun w => (w.1.1, ⟨w.1.2, w.2.2⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩
    have ht : homologyHom f (n + 1) t =
        homologyHom slice (n + 1) (homologyHom (prodFst X B) (n + 1) t) := by
      rw [homologyHom_comp_apply]
      exact homologyHom_congr (hslice B f val rfl) (n + 1) t
    have hb : homologyHom (Chains.inclusion U) (n + 1) b =
        homologyHom slice (n + 1) (homologyHom ((prodFst X U0).comp split) (n + 1) b) := by
      have e : Chains.inclusion U = inclU.comp split := rfl
      rw [e, ← homologyHom_comp_apply,
        homologyHom_congr (hslice U0 inclU ⟨Subtype.val, continuous_subtype_val⟩ rfl),
        ← homologyHom_comp_apply slice, homologyHom_comp_apply (prodFst X U0) split]
    rw [ht, hb, ← map_add] at htb
    have hz0 : z - homologyHom ι (n + 1) τ = 0 := by
      have h := congrArg (homologyHom (prodFst X S) (n + 1)) htb
      rw [map_sub, h1, homologyHom_comp_apply, homologyHom_comp_apply,
        show (prodFst X S).comp ι = ContinuousMap.const S x0 from rfl,
        show (prodFst X S).comp slice = ContinuousMap.id X from rfl, homologyHom_const,
        homologyHom_id_apply, sub_zero] at h
      rw [htb, ← h, map_zero]
    rw [sub_eq_zero] at hz0
    have hτz : τ = 0 := by
      have h := congrArg (homologyHom ⟨Prod.snd, continuous_snd⟩ (n + 1)) hz0
      rw [h2, homologyHom_comp_apply,
        show (⟨Prod.snd, continuous_snd⟩ : C(X × S, S)).comp ι = ContinuousMap.id S from rfl,
        homologyHom_id_apply] at h
      exact h.symm
    rw [hz0, hτz, map_zero]

lemma reflectionEquiv_apply (d : ℕ) (v : Fin (d + 1) → ℝ) :
    reflectionEquiv d v = update v (Fin.last d) (-v (Fin.last d)) := by
  induction d with
  | zero =>
    funext i
    rw [show i = Fin.last 0 from Subsingleton.elim (α := Fin 1) _ _, update_self]
    rfl
  | succ d ih =>
    change Fin.cons (α := fun _ => ℝ) (v 0) (reflectionEquiv d (Fin.tail v)) = _
    rw [ih, Fin.cons_update, Fin.cons_self_tail]
    rfl

section Chart

variable (m : ℕ)

def chartSquare (v : Fin (m + 2) → ℝ) : ℝ := ∑ i, v i ^ 2

lemma chartSquare_nonneg (v : Fin (m + 2) → ℝ) : 0 ≤ chartSquare m v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def chartPoint (v : Fin (m + 2) → ℝ) : EuclideanSpace ℝ (Fin (m + 3)) :=
  WithLp.toLp 2 (Fin.cons ((1 - chartSquare m v) / (1 + chartSquare m v))
    fun i => 2 * v i / (1 + chartSquare m v))

lemma norm_chartPoint (v : Fin (m + 2) → ℝ) : ‖chartPoint m v‖ = 1 := by
  have h : (1 : ℝ) + chartSquare m v ≠ 0 := by
    have := chartSquare_nonneg m v
    positivity
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  change ((1 - chartSquare m v) / (1 + chartSquare m v)) ^ 2 +
    ∑ i, (2 * v i / (1 + chartSquare m v)) ^ 2 = 1
  have e : ∑ i, (2 * v i / (1 + chartSquare m v)) ^ 2 =
      4 * chartSquare m v / (1 + chartSquare m v) ^ 2 := by
    rw [chartSquare, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [div_pow, mul_pow]; norm_num [chartSquare]
  rw [e]
  field_simp
  ring

lemma continuous_chartPoint : Continuous (chartPoint m) := by
  have hq : Continuous (chartSquare m) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have h (v : Fin (m + 2) → ℝ) : (1 : ℝ) + chartSquare m v ≠ 0 := by
    have := chartSquare_nonneg m v
    positivity
  refine (PiLp.continuous_toLp 2 _).comp (Continuous.finCons ?_ (continuous_pi fun i => ?_))
  · exact (continuous_const.sub hq).div (continuous_const.add hq) h
  · exact (continuous_const.mul (continuous_apply i)).div (continuous_const.add hq) h

lemma chartDenominator {m : ℕ} (u : capSet (-pole (m + 2))) : 0 < 1 + u.1.1.1 0 := by
  have h1 : ‖u.1.1‖ = 1 := norm_sphere u.1
  have h2 : ‖u.1.1‖ ^ 2 = ∑ i, u.1.1 i ^ 2 := EuclideanSpace.real_norm_sq_eq _
  rw [h1, one_pow, Fin.sum_univ_succ] at h2
  have h3 : 0 ≤ ∑ i : Fin (m + 2), u.1.1 i.succ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : -1 ≤ u.1.1 0 := by nlinarith
  rcases h4.lt_or_eq with h5 | h5
  · linarith
  refine absurd ?_ u.2
  rw [mem_singleton_iff]
  have h6 : ∑ i : Fin (m + 2), u.1.1 i.succ ^ 2 = 0 := by
    rw [← h5] at h2
    linarith
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h6
  refine Subtype.ext (PiLp.ext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [show ((-pole (m + 2) : HandleSphere (m + 3)) : Ambient (m + 3)) 0 = -1 from
      coe_neg_pole_zero (m + 2), h5]
  · rw [pow_eq_zero_iff two_ne_zero |>.1 (h7 i (Finset.mem_univ _))]
    change (0 : ℝ) = -((pole (m + 2) : Ambient (m + 3)) i.succ)
    rw [show (pole (m + 2) : Ambient (m + 3)) i.succ = 0 from
      by simp [pole, Fin.succ_ne_zero], neg_zero]

def sphereChart : capSet (-pole (m + 2)) ≃ₜ (Fin (m + 2) → ℝ) where
  toFun u i := u.1.1.1 i.succ / (1 + u.1.1.1 0)
  invFun v := ⟨⟨chartPoint m v, mem_sphere_zero_iff_norm.2 (norm_chartPoint m v)⟩, fun h => by
    have h1 := congrArg (fun y : HandleSphere (m + 3) => (y : Ambient (m + 3)) 0)
      (mem_singleton_iff.1 h)
    have h2 := chartSquare_nonneg m v
    change (1 - chartSquare m v) / (1 + chartSquare m v) =
      ((-pole (m + 2) : HandleSphere (m + 3)) : Ambient (m + 3)) 0 at h1
    rw [show ((-pole (m + 2) : HandleSphere (m + 3)) : Ambient (m + 3)) 0 = -1 from
      coe_neg_pole_zero (m + 2), div_eq_iff (by positivity)] at h1
    linarith⟩
  left_inv u := by
    have hd := chartDenominator u
    have h1 : ‖u.1.1‖ = 1 := norm_sphere u.1
    have h2 : ‖u.1.1‖ ^ 2 = ∑ i, u.1.1 i ^ 2 := EuclideanSpace.real_norm_sq_eq _
    rw [h1, one_pow, Fin.sum_univ_succ] at h2
    have hq : chartSquare m (fun i => u.1.1.1 i.succ / (1 + u.1.1.1 0)) =
        (1 - u.1.1 0) / (1 + u.1.1 0) := by
      have e : chartSquare m (fun i => u.1.1.1 i.succ / (1 + u.1.1.1 0)) =
          (∑ i : Fin (m + 2), u.1.1 i.succ ^ 2) / (1 + u.1.1 0) ^ 2 := by
        rw [chartSquare, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => div_pow _ _ _
      rw [e, show ∑ i : Fin (m + 2), u.1.1 i.succ ^ 2 = 1 - u.1.1 0 ^ 2 by linarith]
      field_simp
      ring
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    · change (1 - chartSquare m _) / (1 + chartSquare m _) = u.1.1 0
      rw [hq]
      field_simp
      ring
    · change 2 * (u.1.1 i.succ / (1 + u.1.1 0)) / (1 + chartSquare m _) = u.1.1 i.succ
      rw [hq]
      field_simp
      ring
  right_inv v := by
    have h : (1 : ℝ) + chartSquare m v ≠ 0 := by
      have := chartSquare_nonneg m v
      positivity
    funext i
    change 2 * v i / (1 + chartSquare m v) /
      (1 + (1 - chartSquare m v) / (1 + chartSquare m v)) = v i
    field_simp
    ring
  continuous_toFun := by
    have h (i : Fin (m + 3)) : Continuous fun u : capSet (-pole (m + 2)) => u.1.1.1 i :=
      (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact continuous_pi fun i => (h i.succ).div (continuous_const.add (h 0))
      fun u => (chartDenominator u).ne'
  continuous_invFun :=
    ((continuous_chartPoint m).subtype_mk _).subtype_mk _

end Chart

lemma norm_sphereReflect {k : ℕ} {u : EuclideanSpace ℝ (Fin (k + 1))} (h : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin (k + 1))) : ‖sphereReflect u v‖ = ‖v‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
  change ‖v - (2 : ℝ) • (innerSL ℝ u v) • u‖ ^ 2 = ‖v‖ ^ 2
  rw [smul_smul, norm_sub_sq_real, real_inner_smul_right, norm_smul, h, innerSL_apply_apply,
    real_inner_comm, mul_one, Real.norm_eq_abs, sq_abs]
  ring

def lastReflect (m : ℕ) : C(HandleSphere (m + 3), HandleSphere (m + 3)) :=
  ⟨fun u => ⟨sphereReflect (EuclideanSpace.single (Fin.last (m + 2)) 1) u.1, by
    rw [mem_sphere_zero_iff_norm, norm_sphereReflect (by rw [PiLp.norm_single, norm_one]),
      norm_sphere]⟩,
    ((sphereReflect _).continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma lastReflect_apply (m : ℕ) (u : HandleSphere (m + 3)) (i : Fin (m + 3)) :
    (lastReflect m u).1 i = if i = Fin.last (m + 2) then -u.1 i else u.1 i := by
  change u.1 i - 2 * ((innerSL ℝ (EuclideanSpace.single (Fin.last (m + 2)) (1 : ℝ)) u.1) *
    (EuclideanSpace.single (Fin.last (m + 2)) (1 : ℝ) : Ambient (m + 3)) i) = _
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
    PiLp.single_apply]
  split_ifs with h
  · rw [h]
    ring
  · ring

theorem exists_homology_sphere_equiv (m : ℕ) :
    Nonempty (Homology ℤ (HandleSphere (m + 3)) (m + 2) ≃ₗ[ℤ] ℤ) ∧
      ∀ a, homologyHom (lastReflect m) (m + 2) a = -a := by
  let S := HandleSphere (m + 3)
  let p : S := pole (m + 2)
  let C := capSet (-p)
  let U : Set S := {p}ᶜ
  let val : C(C, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hU : IsOpen U := isOpen_compl_singleton
  have hval : IsOpenEmbedding val := isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have hp : p ≠ -p := pole_ne_neg (m + 2)
  have hcover : range val ∪ U = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases h : y = p
    · exact Or.inl ⟨⟨y, h ▸ hp⟩, rfl⟩
    · exact Or.inr h
  have : ContractibleSpace U := contractible_capSet p
  have hbij : Bijective ((supportedComplex ℤ U).projection.homologyMap (m + 2)) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨a, rfl⟩ := (exact_inclusion_projection U (m + 2) x).1 hx
      have : Subsingleton (Homology ℤ U (m + 2)) := subsingleton_of_contractible ℤ (m + 1)
      rw [Subsingleton.elim a 0, map_zero]
    · intro y
      refine ((supportedComplex ℤ U).shortExact.exact_right (m + 1) y).1 ?_
      have h1 : Subsingleton (Homology ℤ U (m + 1)) := subsingleton_of_contractible ℤ m
      have : Subsingleton ((supportedComplex ℤ U).complex.Homology (m + 1)) :=
        (subspaceEquiv U (m + 1)).symm.toEquiv.subsingleton
      exact Subsingleton.elim _ _
  let h : C(C, Fin (m + 2) → ℝ) := sphereChart m
  let hinv : C(Fin (m + 2) → ℝ, C) := (sphereChart m).symm
  have hp0 : sphereChart m ⟨p, hp⟩ = 0 := by
    funext i
    change (pole (m + 2) : Ambient (m + 3)) i.succ / _ = 0
    rw [show (pole (m + 2) : Ambient (m + 3)) i.succ = 0 from
      by simp [pole, Fin.succ_ne_zero], zero_div]
  have hmaps : MapsTo h (val ⁻¹' U) {0}ᶜ := fun y hy h0 => by
    refine hy (congrArg Subtype.val ((sphereChart m).injective
      (show sphereChart m y = sphereChart m ⟨p, hp⟩ from h0.trans hp0.symm)))
  have hmaps' : MapsTo hinv {0}ᶜ (val ⁻¹' U) := fun v hv h0 => by
    have e : (sphereChart m).symm v = ⟨p, hp⟩ := Subtype.ext h0
    refine hv ?_
    rw [mem_singleton_iff, ← (sphereChart m).apply_symm_apply v, e, hp0]
  let H := (Relative.inducedMap ℤ (val ⁻¹' U) {0}ᶜ h hmaps).homologyMap (m + 2)
  have hH : Bijective H := by
    have comp_id {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)
        (f : C(X, Y)) (g : C(Y, X)) (hf : MapsTo f A B) (hg : MapsTo g B A)
        (e : g.comp f = ContinuousMap.id X) (n : ℕ) (x : (Relative.complex ℤ A).Homology n) :
        (Relative.inducedMap ℤ B A g hg).homologyMap n
          ((Relative.inducedMap ℤ A B f hf).homologyMap n x) = x := by
      have e1 : (inducedMap ℤ g).comp (inducedMap ℤ f) =
          (inducedMap ℤ (ContinuousMap.id X)) := by
        rw [← inducedMap_comp, e]
      have e2 : (Relative.inducedMap ℤ B A g hg).comp (Relative.inducedMap ℤ A B f hf) =
          ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩ := by
        refine ChainMap.ext (funext fun i => ?_)
        refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
        refine congrArg (Submodule.Quotient.mk (p := (supportedComplex ℤ A).chains i)) ?_
        refine (LinearMap.congr_fun (congrFun (congrArg ChainMap.f e1) i) c).trans ?_
        change push ℤ (ContinuousMap.id X) i c = c
        exact push_id ℤ i c
      rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, e2]
      obtain ⟨c, hc, rfl⟩ := (Relative.complex ℤ A).exists_representative n x
      rfl
    have e1 : hinv.comp h = ContinuousMap.id C :=
      ContinuousMap.ext (sphereChart m).symm_apply_apply
    have e2 : h.comp hinv = ContinuousMap.id _ :=
      ContinuousMap.ext (sphereChart m).apply_symm_apply
    exact ⟨LeftInverse.injective (g := (Relative.inducedMap ℤ _ _ hinv hmaps').homologyMap (m + 2))
      (comp_id _ _ h hinv hmaps hmaps' e1 (m + 2)),
      RightInverse.surjective (g := (Relative.inducedMap ℤ _ _ hinv hmaps').homologyMap (m + 2))
        (comp_id _ _ hinv h hmaps' hmaps e2 (m + 2))⟩
  let Φ : Homology ℤ S (m + 2) ≃ₗ[ℤ]
      Relative.Homology ℤ ({0}ᶜ : Set (Fin (m + 2) → ℝ)) (m + 2) :=
    (LinearEquiv.ofBijective _ hbij).trans
      ((excisionEquiv val hU hval hcover (m + 2)).symm.trans (LinearEquiv.ofBijective H hH))
  refine ⟨?_, fun a => ?_⟩
  · obtain ⟨d, -, e, -⟩ := EvenSurgery.exists_localGenerator_vectorSpace
      (E := Fin (m + 2) → ℝ) (j := m + 1) (Module.finrank_fin_fun ℝ)
    exact ⟨Φ.trans e⟩
  · have hrp : lastReflect m p = p := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      rw [lastReflect_apply]
      split_ifs with hi
      · have h0 : i ≠ 0 := hi ▸ (Fin.last_pos' (n := m + 2)).ne'
        rw [show (p.1 : Ambient (m + 3)) i = 0 from by simp [p, pole, h0], neg_zero]
      · rfl
    have h0last : (0 : Fin (m + 3)) ≠ Fin.last (m + 2) := (Fin.last_pos' (n := m + 2)).ne
    have hrU : MapsTo (lastReflect m) U U := fun y hy h0 => by
      have invol : ∀ y, lastReflect m (lastReflect m y) = y := fun y => by
        refine Subtype.ext (PiLp.ext fun i => ?_)
        rw [lastReflect_apply, lastReflect_apply]
        split_ifs with hi
        · exact neg_neg _
        · rfl
      refine hy (mem_singleton_iff.2 ?_)
      rw [← invol y, mem_singleton_iff.1 h0, hrp]
    have hrC (y : C) : lastReflect m y.1 ∈ capSet (-p) := fun h0 => by
      refine y.2 (mem_singleton_iff.2 (Subtype.ext (PiLp.ext fun i => ?_)))
      have h1 := congrArg (fun w : S => (w : Ambient (m + 3)) i) (mem_singleton_iff.1 h0)
      change (lastReflect m y.1).1 i = -(p.1 i) at h1
      rw [lastReflect_apply] at h1
      change y.1.1 i = -(p.1 i)
      split_ifs at h1 with hi
      · have h0 : i ≠ 0 := hi ▸ h0last.symm
        have hpi : (p.1 : Ambient (m + 3)) i = 0 := by simp [p, pole, h0]
        rw [hpi, neg_zero] at h1 ⊢
        exact neg_eq_zero.1 h1
      · exact h1
    let rC : C(C, C) := ⟨fun y => ⟨lastReflect m y.1, hrC y⟩,
      ((lastReflect m).continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hrCU : MapsTo rC (val ⁻¹' U) (val ⁻¹' U) := fun y hy => hrU hy
    have hchart : h.comp rC = (reflectionEquiv (m + 1) : C(Fin (m + 2) → ℝ, Fin (m + 2) → ℝ)).comp
        h := by
      refine ContinuousMap.ext fun y => ?_
      change sphereChart m (rC y) = reflectionEquiv (m + 1) (sphereChart m y)
      rw [reflectionEquiv_apply]
      funext i
      change (lastReflect m y.1).1 i.succ / (1 + (lastReflect m y.1).1 0) = _
      rw [lastReflect_apply, lastReflect_apply, ite_eq_right h0last]
      by_cases hi : i = Fin.last (m + 1)
      · subst hi
        rw [ite_eq_left (Fin.succ_last (m + 1)), update_self]
        exact neg_div _ _
      · rw [ite_eq_right (fun h => hi (Fin.succ_injective _
          (h.trans (Fin.succ_last (m + 1)).symm))), update_of_ne hi]
        rfl
    refine Φ.injective ?_
    rw [map_neg]
    set b := (excisionEquiv val hU hval hcover (m + 2)).symm
      ((supportedComplex ℤ U).projection.homologyMap (m + 2) a) with hb
    have hnat : (excisionEquiv val hU hval hcover (m + 2)).symm
        ((supportedComplex ℤ U).projection.homologyMap (m + 2)
          (homologyHom (lastReflect m) (m + 2) a)) =
        (Relative.inducedMap ℤ (val ⁻¹' U) (val ⁻¹' U) rC hrCU).homologyMap (m + 2) b := by
      rw [LinearEquiv.symm_apply_eq]
      have h2 : (supportedComplex ℤ U).projection.homologyMap (m + 2)
          (homologyHom (lastReflect m) (m + 2) a) =
          (Relative.inducedMap ℤ U U (lastReflect m) hrU).homologyMap (m + 2)
            ((supportedComplex ℤ U).projection.homologyMap (m + 2) a) := by
        change ((supportedComplex ℤ U).projection.homologyMap (m + 2))
          ((inducedMap ℤ (lastReflect m)).homologyMap (m + 2) a) = _
        rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, ← LinearMap.comp_apply
          ((Relative.inducedMap ℤ U U (lastReflect m) hrU).homologyMap (m + 2)),
          ← ChainMap.homologyMap_comp]
        rfl
      have h3 : (supportedComplex ℤ U).projection.homologyMap (m + 2) a =
          (excisionMap val (U := U)).homologyMap (m + 2) b :=
        ((excisionEquiv val hU hval hcover (m + 2)).apply_symm_apply _).symm
      have h4 : (Relative.inducedMap ℤ U U (lastReflect m) hrU).comp (excisionMap val (U := U)) =
          (excisionMap val (U := U)).comp
            (Relative.inducedMap ℤ (val ⁻¹' U) (val ⁻¹' U) rC hrCU) := by
        have e : (inducedMap ℤ (lastReflect m)).comp (inducedMap ℤ val) =
            (inducedMap ℤ val).comp (inducedMap ℤ rC) := by
          rw [← inducedMap_comp, ← inducedMap_comp,
            show (lastReflect m).comp val = val.comp rC from rfl]
        refine ChainMap.ext (funext fun i => ?_)
        refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
        exact congrArg (Submodule.Quotient.mk (p := (supportedComplex ℤ U).chains i))
          (LinearMap.congr_fun (congrFun (congrArg ChainMap.f e) i) c)
      change _ = (excisionMap val (U := U)).homologyMap (m + 2) _
      rw [h2, h3, ← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, h4,
        ChainMap.homologyMap_comp, LinearMap.comp_apply]
    change H ((excisionEquiv val hU hval hcover (m + 2)).symm
      ((supportedComplex ℤ U).projection.homologyMap (m + 2)
        (homologyHom (lastReflect m) (m + 2) a))) = -H b
    rw [hnat, ← relative_reflection (m + 1) (H b)]
    change (Relative.inducedMap ℤ (val ⁻¹' U) {0}ᶜ h hmaps).homologyMap (m + 2)
      ((Relative.inducedMap ℤ (val ⁻¹' U) (val ⁻¹' U) rC hrCU).homologyMap (m + 2) b) =
      (Relative.inducedMap ℤ _ _ _ (mapsTo_punctured (reflectionEquiv (m + 1)))).homologyMap (m + 2)
        ((Relative.inducedMap ℤ (val ⁻¹' U) {0}ᶜ h hmaps).homologyMap (m + 2) b)
    rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, ← LinearMap.comp_apply
      ((Relative.inducedMap ℤ _ _ _ (mapsTo_punctured (reflectionEquiv (m + 1)))).homologyMap
        (m + 2)), ← ChainMap.homologyMap_comp]
    have e : (inducedMap ℤ h).comp (inducedMap ℤ rC) =
        (inducedMap ℤ (reflectionEquiv (m + 1) : C(Fin (m + 2) → ℝ, Fin (m + 2) → ℝ))).comp
          (inducedMap ℤ h) := by
      rw [← inducedMap_comp, ← inducedMap_comp, hchart]
    refine congrArg (fun F => ChainMap.homologyMap F (m + 2) b) ?_
    refine ChainMap.ext (funext fun i => ?_)
    refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
    exact congrArg (Submodule.Quotient.mk
      (p := (supportedComplex ℤ ({0}ᶜ : Set (Fin (m + 2) → ℝ))).chains i))
      (LinearMap.congr_fun (congrFun (congrArg ChainMap.f e) i) c)

section Clutch

variable {k : ℕ}

lemma norm_clutch (a b : ℕ) {u : EuclideanSpace ℝ (Fin (k + 1))} (h : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin (k + 1))) : ‖clutch a b u v‖ = ‖v‖ := by
  have h0 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have key (f : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
      (hf : ∀ w, ‖f w‖ = ‖w‖) (n : ℕ) : ∀ w, ‖(f ^ n) w‖ = ‖w‖ := by
    induction n with
    | zero => exact fun w => rfl
    | succ n ih =>
      intro w
      rw [pow_succ]
      exact (ih (f w)).trans (hf w)
  refine (key (sphereReflect u * baseReflect k) (fun w => ?_) a _).trans
    (key (baseReflect k * sphereReflect u) (fun w => ?_) b v)
  · exact (norm_sphereReflect h _).trans (norm_sphereReflect h0 _)
  · exact (norm_sphereReflect h0 _).trans (norm_sphereReflect h _)

def baseVector (k : ℕ) : HandleSphere (k + 1) :=
  ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

lemma mem_sphere_clutch (a b : ℕ) (u : HandleSphere (k + 1)) :
    clutch a b u.1 (baseVector k).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_clutch a b (norm_sphere u), norm_sphere]

def clutchMap (a b : ℕ) : C(HandleSphere (k + 1), HandleSphere (k + 1)) where
  toFun u := ⟨clutch a b u.1 (baseVector k).1, mem_sphere_clutch a b u⟩
  continuous_toFun :=
    (((contDiff_clutch a b).continuous.comp continuous_subtype_val).clm_apply
      continuous_const).subtype_mk (mem_sphere_clutch a b)

def negMap (k : ℕ) : C(HandleSphere (k + 1), HandleSphere (k + 1)) :=
  ⟨fun u => -u, continuous_neg⟩

lemma negMap_homotopic_id (h : Odd k) : (negMap k).Homotopic (ContinuousMap.id _) := by
  obtain ⟨r, hr⟩ : ∃ r, k + 1 = r * 2 := by
    obtain ⟨n, rfl⟩ := h
    exact ⟨n + 1, by ring⟩
  let e : Fin r × Fin 2 ≃ Fin (k + 1) := finProdFinEquiv.trans (finCongr hr.symm)
  let J (u : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
    WithLp.toLp 2 fun i =>
      if (e.symm i).2 = 0 then -u (e ((e.symm i).1, 1)) else u (e ((e.symm i).1, 0))
  have hJ : Continuous J := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    split_ifs
    · exact (PiLp.continuous_apply 2 _ _).neg
    · exact PiLp.continuous_apply 2 _ _
  have hJ0 (u i) : J u (e (i, 0)) = -u (e (i, 1)) := by
    change (if (e.symm (e (i, 0))).2 = 0 then _ else _) = _
    rw [e.symm_apply_apply, ite_eq_left rfl]
  have hJ1 (u i) : J u (e (i, 1)) = u (e (i, 0)) := by
    change (if (e.symm (e (i, 1))).2 = 0 then _ else _) = _
    rw [e.symm_apply_apply, ite_eq_right one_ne_zero]
  have hsq (u : EuclideanSpace ℝ (Fin (k + 1))) :
      ‖u‖ ^ 2 = ∑ i, (u (e (i, 0)) ^ 2 + u (e (i, 1)) ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, ← e.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_two _
  have hn (t : ℝ) (u : EuclideanSpace ℝ (Fin (k + 1))) :
      ‖Real.cos t • u + Real.sin t • J u‖ = ‖u‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, hsq, hsq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hJ0, hJ1]
    linear_combination (u (e (i, 0)) ^ 2 + u (e (i, 1)) ^ 2) * Real.sin_sq_add_cos_sq t
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => ⟨Real.cos (Real.pi * p.1) • p.2.1 + Real.sin (Real.pi * p.1) • J p.2.1, by
      rw [mem_sphere_zero_iff_norm, hn, norm_sphere]⟩
    continuous_toFun := ?_
    map_zero_left := fun u => ?_
    map_one_left := fun u => ?_ }⟩
  · have h1 : Continuous fun p : I × HandleSphere (k + 1) => Real.pi * (p.1 : ℝ) := by fun_prop
    have h2 : Continuous fun p : I × HandleSphere (k + 1) =>
        (p.2.1 : EuclideanSpace ℝ (Fin (k + 1))) := continuous_subtype_val.comp continuous_snd
    exact (((Real.continuous_cos.comp h1).smul h2).add
      ((Real.continuous_sin.comp h1).smul (hJ.comp h2))).subtype_mk _
  · refine Subtype.ext ?_
    change Real.cos (Real.pi * ((0 : I) : ℝ)) • u.1 +
      Real.sin (Real.pi * ((0 : I) : ℝ)) • J u.1 = u.1
    rw [Set.Icc.coe_zero, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  · refine Subtype.ext ?_
    change Real.cos (Real.pi * ((1 : I) : ℝ)) • u.1 +
      Real.sin (Real.pi * ((1 : I) : ℝ)) • J u.1 = -u.1
    rw [Set.Icc.coe_one, mul_one, Real.cos_pi, Real.sin_pi, neg_one_smul, zero_smul, add_zero]

theorem homologyHom_clutchMap (m : ℕ) (hodd : Odd (m + 2))
    (c0 : Homology ℤ (HandleSphere (m + 3)) (m + 2)) (a b : ℕ) (hab : a = 0 ∨ b = 0) :
    homologyHom (clutchMap (k := m + 2) a b) (m + 2) c0 = (2 * ((a : ℤ) - b)) • c0 := by
  let S := HandleSphere (m + 3)
  have : PathConnectedSpace S := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 3)
  let e0 : S := baseVector (m + 2)
  let z0 : S := ⟨EuclideanSpace.single (Fin.last (m + 2)) 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  have decomp (F : C(S × S, S)) (g1 g2 : C(S, S)) (u0 v0 : S) :
      homologyHom (F.comp (g1.prodMk g2)) (m + 2) c0 =
        homologyHom (F.comp ((ContinuousMap.id S).prodMk (ContinuousMap.const S v0))) (m + 2)
          (homologyHom g1 (m + 2) c0) +
        homologyHom (F.comp ((ContinuousMap.const S u0).prodMk (ContinuousMap.id S))) (m + 2)
          (homologyHom g2 (m + 2) c0) := by
    let ι1 : C(S, S × S) := (ContinuousMap.id S).prodMk (ContinuousMap.const S v0)
    let ι2 : C(S, S × S) := (ContinuousMap.const S u0).prodMk (ContinuousMap.id S)
    let pr1 : C(S × S, S) := ⟨Prod.fst, continuous_fst⟩
    let pr2 : C(S × S, S) := ⟨Prod.snd, continuous_snd⟩
    have h : homologyHom (g1.prodMk g2) (m + 2) c0 =
        homologyHom ι1 (m + 2) (homologyHom g1 (m + 2) c0) +
          homologyHom ι2 (m + 2) (homologyHom g2 (m + 2) c0) := by
      rw [← sub_eq_zero]
      refine homology_prod_sphere_eq_zero (m + 2) S _ ?_ fun _ => ?_
      · change homologyHom pr2 (m + 2) _ = 0
        rw [map_sub, map_add, homologyHom_comp_apply pr2 (g1.prodMk g2),
          homologyHom_comp_apply pr2 ι1, homologyHom_comp_apply pr2 ι2,
          show pr2.comp (g1.prodMk g2) = g2 from rfl,
          show pr2.comp ι1 = ContinuousMap.const S v0 from rfl,
          show pr2.comp ι2 = ContinuousMap.id S from rfl, homologyHom_const, homologyHom_id_apply,
          zero_add, sub_self]
      · change homologyHom pr1 (m + 2) _ = 0
        rw [map_sub, map_add, homologyHom_comp_apply pr1 (g1.prodMk g2),
          homologyHom_comp_apply pr1 ι1, homologyHom_comp_apply pr1 ι2,
          show pr1.comp (g1.prodMk g2) = g1 from rfl,
          show pr1.comp ι1 = ContinuousMap.id S from rfl,
          show pr1.comp ι2 = ContinuousMap.const S u0 from rfl, homologyHom_const,
          homologyHom_id_apply, add_zero, sub_self]
    rw [← homologyHom_comp_apply F (g1.prodMk g2), h, map_add, homologyHom_comp_apply F ι1,
      homologyHom_comp_apply F ι2]
  have hr : Continuous fun p : S × S => sphereReflect (k := m + 2) p.1.1 :=
    contDiff_sphereReflect.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have h0 : ‖(baseVector (m + 2)).1‖ = 1 := norm_sphere _
  let F : C(S × S, S) := ⟨fun p => ⟨sphereReflect p.1.1 p.2.1, by
    rw [mem_sphere_zero_iff_norm, norm_sphereReflect (norm_sphere p.1), norm_sphere]⟩,
    continuous_induced_rng.2 (hr.clm_apply (continuous_subtype_val.comp continuous_snd))⟩
  let G : C(S × S, S) := ⟨fun p => ⟨sphereReflect p.1.1 (baseReflect (m + 2) p.2.1), by
    rw [mem_sphere_zero_iff_norm, norm_sphereReflect (norm_sphere p.1)]
    exact (norm_sphereReflect h0 _).trans (norm_sphere p.2)⟩,
    continuous_induced_rng.2 (hr.clm_apply ((baseReflect (m + 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)))⟩
  have hneg (x : Homology ℤ S (m + 2)) : homologyHom (negMap (m + 2)) (m + 2) x = x := by
    rw [homologyHom_congr (negMap_homotopic_id hodd), homologyHom_id_apply]
  let A : C(S, S) := F.comp ((ContinuousMap.id S).prodMk (ContinuousMap.const S e0))
  have hA : homologyHom A (m + 2) c0 = (2 : ℤ) • c0 := by
    have h := decomp F (ContinuousMap.id S) (ContinuousMap.id S) z0 e0
    have e1 : F.comp ((ContinuousMap.id S).prodMk (ContinuousMap.id S)) = negMap (m + 2) := by
      refine ContinuousMap.ext fun u => Subtype.ext ?_
      change u.1 - (2 : ℝ) • (innerSL ℝ u.1 u.1) • u.1 = -u.1
      rw [innerSL_self_of_norm (norm_sphere u), one_smul]
      module
    have e2 : F.comp ((ContinuousMap.const S z0).prodMk (ContinuousMap.id S)) = lastReflect m := rfl
    rw [e1, e2, hneg, homologyHom_id_apply, (exists_homology_sphere_equiv m).2] at h
    rw [two_zsmul]
    change c0 = homologyHom A (m + 2) c0 + -c0 at h
    rw [← sub_eq_add_neg, eq_sub_iff_add_eq] at h
    exact h.symm
  have hG (h : C(S, S)) : homologyHom (G.comp ((ContinuousMap.id S).prodMk h)) (m + 2) c0 =
      (2 : ℤ) • c0 + homologyHom h (m + 2) c0 := by
    have e1 : G.comp ((ContinuousMap.id S).prodMk (ContinuousMap.const S e0)) =
        (negMap (m + 2)).comp A := by
      refine ContinuousMap.ext fun u => Subtype.ext ?_
      change sphereReflect u.1 (baseReflect (m + 2) e0.1) = -(sphereReflect u.1 e0.1)
      have e : baseReflect (m + 2) e0.1 = -e0.1 := by
        change e0.1 - (2 : ℝ) • (innerSL ℝ e0.1 e0.1) • e0.1 = -e0.1
        rw [innerSL_self_of_norm (norm_sphere e0), one_smul]
        module
      rw [e, map_neg]
    have e2 : G.comp ((ContinuousMap.const S e0).prodMk (ContinuousMap.id S)) =
        ContinuousMap.id S := by
      refine ContinuousMap.ext fun v => Subtype.ext ?_
      exact DFunLike.congr_fun (baseReflect_mul_self (k := m + 2)) v.1
    have h1 := decomp G (ContinuousMap.id S) h e0 e0
    rw [e1, e2, homologyHom_id_apply, homologyHom_id_apply,
      ← homologyHom_comp_apply (negMap (m + 2)) A, hneg, hA] at h1
    exact h1
  have hzero : homologyHom (clutchMap (k := m + 2) 0 0) (m + 2) c0 = 0 := by
    have e : clutchMap (k := m + 2) 0 0 = ContinuousMap.const S e0 := rfl
    rw [e, homologyHom_const]
  have hpos (a : ℕ) : homologyHom (clutchMap (k := m + 2) a 0) (m + 2) c0 = (2 * (a : ℤ)) • c0 := by
    induction a with
    | zero => rw [hzero, Nat.cast_zero, mul_zero, zero_smul]
    | succ a ih =>
      have e : clutchMap (k := m + 2) (a + 1) 0 =
          G.comp ((ContinuousMap.id S).prodMk (clutchMap a 0)) := by
        refine ContinuousMap.ext fun u => Subtype.ext ?_
        change clutch (a + 1) 0 u.1 e0.1 =
          sphereReflect u.1 (baseReflect (m + 2) (clutch a 0 u.1 e0.1))
        unfold clutch alternating
        rw [pow_succ', pow_zero, mul_one, mul_one]
        rfl
      rw [e, hG, ih, ← add_smul]
      congr 1
      push_cast
      ring
  have hnegp (b : ℕ) :
      homologyHom (clutchMap (k := m + 2) 0 b) (m + 2) c0 = (-(2 * (b : ℤ))) • c0 := by
    induction b with
    | zero => rw [hzero, Nat.cast_zero, mul_zero, neg_zero, zero_smul]
    | succ b ih =>
      have e : G.comp ((ContinuousMap.id S).prodMk (clutchMap 0 (b + 1))) =
          clutchMap (k := m + 2) 0 b := by
        refine ContinuousMap.ext fun u => Subtype.ext ?_
        change sphereReflect u.1 (baseReflect (m + 2) (clutch 0 (b + 1) u.1 e0.1)) =
          clutch 0 b u.1 e0.1
        have h1 : sphereReflect u.1 * baseReflect (m + 2) *
            (baseReflect (m + 2) * sphereReflect u.1) = 1 := by
          rw [mul_assoc, ← mul_assoc (baseReflect (m + 2)), baseReflect_mul_self, one_mul,
            sphereReflect_mul_self (norm_sphere u)]
        have h2 : sphereReflect u.1 * baseReflect (m + 2) * clutch 0 (b + 1) u.1 =
            clutch 0 b u.1 := by
          unfold clutch alternating
          rw [pow_zero, one_mul, one_mul, pow_succ', ← mul_assoc, h1, one_mul]
        exact DFunLike.congr_fun h2 e0.1
      have h := hG (clutchMap (k := m + 2) 0 (b + 1))
      rw [e, ih] at h
      rw [← sub_eq_iff_eq_add'.2 h, ← sub_smul]
      congr 1
      push_cast
      ring
  rcases hab with rfl | rfl
  · rw [hnegp, Nat.cast_zero, zero_sub, mul_neg]
  · rw [hpos, Nat.cast_zero, sub_zero]

end Clutch

end Novikov.HomotopySphere.OddSurgery
