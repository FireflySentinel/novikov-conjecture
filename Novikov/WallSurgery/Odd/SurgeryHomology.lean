module

public import Novikov.HomotopySphere.EvenSurgery.TubeHomology
public import Novikov.WallSurgery.Even.Defs
public import Novikov.WallSurgery.Odd.LocalClass

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (HandleSphere)
open Novikov.HomotopySphere.OddSurgery (Ambient pairComplex sliceInjective injective_of_retraction
  surjective_of_section exact_inclusion_projection subspace_surjective subsingleton_pair
  subsingleton_pair_of_excision excisionMap excisionMap_connecting capSet contractible_capSet pole
  pole_ne_neg bandSet equator isRadial_punctured injective_fst_radial
  isAddCyclic_homology_sphere prodFst homologyHom)
open Novikov.WallSurgery.Even (sphereClass)

universe u v

theorem exists_zsmul_sphereClass_of_pos {k : ℕ} (hk : 1 ≤ k)
    (y : Homology ℤ (HandleSphere (k + 1)) k) : ∃ n : ℤ, y = n • sphereClass k := by
  have h : ∃ z : Homology ℤ (HandleSphere (k + 1)) k, ∀ y, ∃ n : ℤ, y = n • z := by
    have := isAddCyclic_homology_sphere k hk
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := Homology ℤ (HandleSphere (k + 1)) k)
    refine ⟨g, fun y => ?_⟩
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg y)
    exact ⟨n, hn.symm.trans (int_smul_eq_zsmul _ _ _).symm⟩
  exact Classical.epsilon_spec h y

section Slices

variable {D X : Type*} [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace X]

def sliceMap (d : D) : C(X, D × X) :=
  (ContinuousMap.const X d).prodMk (ContinuousMap.id X)

theorem mem_span_slices (n : ℕ) (a : Homology ℤ (D × X) n) :
    a ∈ Submodule.span ℤ (⋃ d : D, range (Homology.map ℤ (sliceMap (X := X) d) n)) := by
  classical
  obtain ⟨z, hz, rfl⟩ := (singularComplex ℤ (D × X)).exists_representative n a
  let pr : C(D × X, X) := ⟨Prod.snd, continuous_snd⟩
  have const : ∀ (m : ℕ) (sg : SingularSimplex (D × X) m) (a b : Simplex m),
      (sg a).1 = (sg b).1 := by
    intro m sg a b
    exact PreconnectedSpace.constant inferInstance (continuous_fst.comp sg.continuous)
  let p : D → (m : ℕ) → Chains ℤ (D × X) m →ₗ[ℤ] Chains ℤ X m := fun d m =>
    linearExtend fun sg => if (sg (vertex 0)).1 = d then generator (pr.comp sg) else 0
  have pgen : ∀ d m (sg : SingularSimplex (D × X) m),
      p d m (generator sg) = if (sg (vertex 0)).1 = d then generator (pr.comp sg) else 0 :=
    fun d m sg => linearExtend_generator _ _
  have comm : ∀ d m (c : Chains ℤ (D × X) (m + 1)),
      p d m (boundary ℤ m c) = boundary ℤ m (p d (m + 1) c) := by
    intro d m c
    refine DFunLike.congr_fun (show (p d m).comp (boundary ℤ m) =
      (boundary ℤ m).comp (p d (m + 1)) from Chains.hom_ext fun sg => ?_) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, boundary_generator, map_sum, pgen]
    have e : ∀ i : Fin (m + 2), ((sg.comp (facet i)) (vertex 0)).1 = (sg (vertex 0)).1 :=
      fun i => const _ sg _ _
    simp only [map_smul, pgen, e]
    split_ifs
    · rw [boundary_generator]
      rfl
    · simp
  have dec : ∀ (c : Chains ℤ (D × X) n) (S : Finset D),
      (∀ sg ∈ c.support, (sg (vertex 0)).1 ∈ S) →
        ∑ d ∈ S, push ℤ (sliceMap d) n (p d n c) = c := by
    intro c S hS
    have gen : ∀ sg : SingularSimplex (D × X) n, (sg (vertex 0)).1 ∈ S →
        ∑ d ∈ S, push ℤ (sliceMap d) n (p d n (generator sg)) = generator sg := by
      intro sg hsg
      rw [Finset.sum_eq_single (sg (vertex 0)).1]
      · rw [pgen, ite_eq_left rfl, push_generator]
        exact congrArg _ (ContinuousMap.ext fun a => Prod.ext (const _ sg _ _) rfl)
      · intro d _ hd
        rw [pgen, ite_eq_right (Ne.symm hd), map_zero]
      · exact fun h => absurd hsg h
    have hc : c = ∑ sg ∈ c.support, c sg • generator sg := by
      conv_lhs => rw [← Finsupp.sum_single c]
      refine Finset.sum_congr rfl fun sg _ => ?_
      rw [generator, Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_rhs => rw [hc]
    conv_lhs => rw [hc]
    simp only [map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sg hsg => ?_
    rw [← Finset.smul_sum, gen sg (hS sg hsg)]
  have cyc : ∀ d, p d n z ∈ (singularComplex ℤ X).cycles n := by
    intro d
    cases n with
    | zero => exact trivial
    | succ m =>
      refine (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 ?_
      have hz' := (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).1 hz
      exact (comm d m z).symm.trans ((congrArg (p d m) hz').trans (map_zero _))
  set c : Chains ℤ (D × X) n := z with hcz
  set S := c.support.image fun sg => (sg (vertex 0)).1
  have h : (singularComplex ℤ (D × X)).cycleClass z hz =
      ∑ d ∈ S, Homology.map ℤ (sliceMap d) n
        ((singularComplex ℤ X).cycleClass (p d n z) (cyc d)) := by
    have hs : ∀ d, Homology.map ℤ (sliceMap (X := X) d) n
        ((singularComplex ℤ X).cycleClass (p d n z) (cyc d)) =
        (singularComplex ℤ (D × X)).cycleClass (push ℤ (sliceMap d) n (p d n z))
          ((inducedMap ℤ (sliceMap d)).maps_cycles (cyc d)) := fun d =>
      ChainMap.homologyMap_cycleClass _ _
    simp only [hs]
    have hsum : ∀ (T : Finset D) (f : D → Chains ℤ (D × X) n)
        (hf : ∀ d, f d ∈ (singularComplex ℤ (D × X)).cycles n)
        (hT : ∑ d ∈ T, f d ∈ (singularComplex ℤ (D × X)).cycles n),
        (singularComplex ℤ (D × X)).cycleClass (∑ d ∈ T, f d) hT =
          ∑ d ∈ T, (singularComplex ℤ (D × X)).cycleClass (f d) (hf d) := by
      intro T f hf hT
      have e : (⟨∑ d ∈ T, f d, hT⟩ : (singularComplex ℤ (D × X)).cycles n) =
          ∑ d ∈ T, ⟨f d, hf d⟩ := Subtype.ext (by simp)
      change (singularComplex ℤ (D × X)).quotientMap n ⟨_, hT⟩ =
        ∑ d ∈ T, (singularComplex ℤ (D × X)).quotientMap n ⟨f d, hf d⟩
      exact (congrArg ((singularComplex ℤ (D × X)).quotientMap n) e).trans (map_sum _ _ _)
    have hT : ∑ d ∈ S, push ℤ (sliceMap d) n (p d n z) ∈
        (singularComplex ℤ (D × X)).cycles n := by
      rw [dec c S fun sg hsg => Finset.mem_image_of_mem _ hsg]
      exact hz
    refine Eq.trans ?_ (hsum S _ (fun d => (inducedMap ℤ (sliceMap d)).maps_cycles (cyc d)) hT)
    congr 1
    exact (dec c S fun sg hsg => Finset.mem_image_of_mem _ hsg).symm
  rw [h]
  exact Submodule.sum_mem _ fun d _ =>
    Submodule.subset_span (mem_iUnion.2 ⟨d, mem_range_self _⟩)

end Slices

section Fibre

variable {Z : Type u} [TopologicalSpace Z]

theorem mem_range_fibre {k : ℕ} (hk : 1 ≤ k) (s₀ : HandleSphere (k + 1))
    (x : Homology ℤ ((Z × HandleSphere (k + 1)) × HandleSphere (k + 1)) k)
    (hx : Homology.map ℤ (ContinuousMap.fst :
      C((Z × HandleSphere (k + 1)) × HandleSphere (k + 1), Z × HandleSphere (k + 1))) k x = 0) :
    x ∈ LinearMap.range (Homology.map ℤ (ContinuousMap.prodMap
      ((ContinuousMap.id Z).prodMk (ContinuousMap.const Z s₀))
      (ContinuousMap.id (HandleSphere (k + 1)))) k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let S := HandleSphere (j + 1 + 1)
  let p : S := pole (j + 1)
  let T : Set (Z × S) := univ ×ˢ capSet p
  let g : C((Z × S) × S, Z × S) := ContinuousMap.fst
  let V : Set ((Z × S) × S) := g ⁻¹' T
  let B : Set (Z × S) := univ ×ˢ capSet (-p)
  let f : C(B, Z × S) := ⟨Subtype.val, continuous_subtype_val⟩
  let F : C(B × S, (Z × S) × S) :=
    ContinuousMap.prodMap f (ContinuousMap.id S)
  let g' : C(B × S, B) := ContinuousMap.fst
  let W : Set (B × S) := g' ⁻¹' (f ⁻¹' T)
  have hBo : IsOpen B := isOpen_univ.prod isOpen_compl_singleton
  have hTo : IsOpen T := isOpen_univ.prod isOpen_compl_singleton
  have hVo : IsOpen V := hTo.preimage g.continuous
  have hfo : IsOpenEmbedding f := hBo.isOpenEmbedding_subtypeVal
  have hFo : IsOpenEmbedding F := hfo.prodMap IsOpenEmbedding.id
  have hne : p ≠ -p := pole_ne_neg (j + 1)
  have hfc : range f ∪ T = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases h : q.2 = p
    · exact Or.inl ⟨⟨q, mem_univ _, fun h' => hne (h.symm.trans h')⟩, rfl⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  have hFc : range F ∪ V = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases h : q.1.2 = p
    · exact Or.inl ⟨(⟨q.1, mem_univ _, fun h' => hne (h.symm.trans h')⟩, q.2), rfl⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  have hg : MapsTo g V T := fun q hq => hq
  have hg' : MapsTo g' W (f ⁻¹' T) := fun q hq => hq
  have hrel : (supportedComplex ℤ V).projection.homologyMap (j + 1) x = 0 := by
    let z := (supportedComplex ℤ V).projection.homologyMap (j + 1) x
    have hgz : (Relative.inducedMap ℤ V T g hg).homologyMap (j + 1) z = 0 := by
      have e : (Relative.inducedMap ℤ V T g hg).homologyMap (j + 1) z =
          (supportedComplex ℤ T).projection.homologyMap (j + 1)
            (Homology.map ℤ g (j + 1) x) := by
        obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ ((Z × S) × S)).exists_representative (j + 1) x
        rfl
      exact e.trans ((congrArg _ hx).trans (map_zero _))
    have hFV : MapsTo F W V := fun _ h => h
    obtain ⟨z', hz'⟩ : ∃ z' : Relative.Homology ℤ W (j + 1),
        (Relative.inducedMap ℤ W V F hFV).homologyMap (j + 1) z' = z :=
      (Relative.excision ℤ F hVo hFo hFc (j + 1)).2 z
    have h₁ : (Relative.inducedMap ℤ (f ⁻¹' T) T f fun _ h => h).homologyMap (j + 1)
        ((Relative.inducedMap ℤ W (f ⁻¹' T) g' hg').homologyMap (j + 1) z') = 0 := by
      have e : (Relative.inducedMap ℤ (f ⁻¹' T) T f fun _ h => h).homologyMap (j + 1)
          ((Relative.inducedMap ℤ W (f ⁻¹' T) g' hg').homologyMap (j + 1) z') =
          (Relative.inducedMap ℤ V T g hg).homologyMap (j + 1)
            ((Relative.inducedMap ℤ W V F hFV).homologyMap (j + 1) z') := by
        refine (relativeMap_comp _ _ _ _ _ _ _ _ _).trans
          (Eq.trans ?_ (relativeMap_comp _ _ _ _ _ _ _ _ _).symm)
        exact relativeMap_congr _ _ _ _ rfl _ _ _ _
      rw [e, hz', hgz]
    have h₂ : (Relative.inducedMap ℤ W (f ⁻¹' T) g' hg').homologyMap (j + 1) z' = 0 :=
      (Relative.excision ℤ f hTo hfo hfc (j + 1)).1 (h₁.trans (map_zero _).symm)
    have h₃ : (supportedComplex ℤ W).shortExact.connecting j z' = 0 := by
      obtain ⟨a, ha⟩ := subspace_surjective W j
        ((supportedComplex ℤ W).shortExact.connecting j z')
      have hn := excisionMap_connecting g' (f ⁻¹' T) j
      have hn' : (supportedComplex ℤ (f ⁻¹' T)).shortExact.connecting j
          ((Relative.inducedMap ℤ W (f ⁻¹' T) g' hg').homologyMap (j + 1) z') =
          (subspaceMap ℤ (f ⁻¹' T)).homologyMap j
            (homologyHom (g'.restrictPreimage (f ⁻¹' T)) j a) := hn z' a ha
      rw [h₂, map_zero] at hn'
      have h₄ : homologyHom (g'.restrictPreimage (f ⁻¹' T)) j a = 0 :=
        (quasiIso_subspaceMap ℤ (f ⁻¹' T) j).1 (hn'.symm.trans (map_zero _).symm)
      have hinj : Injective (homologyHom (g'.restrictPreimage (f ⁻¹' T)) j) := by
        let e : C(W, (f ⁻¹' T : Set B) × S) :=
          ⟨fun q => (⟨q.1.1, q.2⟩, q.1.2), by fun_prop⟩
        let e' : C((f ⁻¹' T : Set B) × S, W) :=
          ⟨fun q => ⟨(q.1.1, q.2), q.1.2⟩, by fun_prop⟩
        have hee : e'.comp e = ContinuousMap.id _ := rfl
        have hfac : g'.restrictPreimage (f ⁻¹' T) = (prodFst (f ⁻¹' T : Set B) S).comp e := rfl
        intro u v huv
        rw [hfac] at huv
        refine injective_of_retraction e e' (hee ▸ ContinuousMap.Homotopic.refl _) j ?_
        refine sliceInjective (j + 1) (f ⁻¹' T : Set B) j (by omega) ?_
        rw [Novikov.HomotopySphere.OddSurgery.homologyHom_comp_apply,
          Novikov.HomotopySphere.OddSurgery.homologyHom_comp_apply]
        exact huv
      have h₅ : a = 0 := hinj (h₄.trans (map_zero _).symm)
      rw [← ha, h₅, map_zero]
    obtain ⟨w, hw⟩ := ((supportedComplex ℤ W).shortExact.exact_right j z').1 h₃
    have hsurj : Surjective (homologyHom (Chains.inclusion W) (j + 1)) := by
      have := contractible_capSet (-p)
      let u₀ : HandleSphere (j + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
      let e₀ : S := (equator (j + 1) u₀).1
      have h₀ : e₀ ≠ pole (j + 1) ∧ e₀ ≠ -pole (j + 1) := (equator (j + 1) u₀).2
      let b₀ : capSet (-p) := ⟨e₀, h₀.2⟩
      obtain ⟨c₀, ⟨H₁⟩⟩ := id_nullhomotopic (capSet (-p))
      have hH : (ContinuousMap.id (capSet (-p))).Homotopic (ContinuousMap.const _ b₀) :=
        ContinuousMap.Homotopic.trans ⟨H₁⟩ ⟨(PathConnectedSpace.somePath c₀ b₀).toHomotopyConst⟩
      obtain ⟨H⟩ := hH
      let sec : C(B × S, W) :=
        ⟨fun q => ⟨(⟨(q.1.1.1, e₀), mem_univ _, h₀.2⟩, q.2), mem_univ _, h₀.1⟩, by fun_prop⟩
      have hHc : Continuous fun w : I × (B × S) =>
          H (w.1, ⟨w.2.1.1.2, w.2.1.2.2⟩) :=
        H.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _))
      refine surjective_of_section _ sec (ContinuousMap.Homotopic.symm ⟨?_⟩) (j + 1)
      exact
        { toFun := fun w => (⟨(w.2.1.1.1, (H (w.1, ⟨w.2.1.1.2, w.2.1.2.2⟩)).1), mem_univ _,
            (H (w.1, ⟨w.2.1.1.2, w.2.1.2.2⟩)).2⟩, w.2.2)
          continuous_toFun := (Continuous.subtype_mk
            ((by fun_prop : Continuous fun w : I × (B × S) => w.2.1.1.1).prodMk
              (continuous_subtype_val.comp hHc)) _).prodMk (by fun_prop)
          map_zero_left := fun q => Prod.ext (Subtype.ext (Prod.ext rfl
            (congrArg Subtype.val (H.apply_zero _)))) rfl
          map_one_left := fun q => Prod.ext (Subtype.ext (Prod.ext rfl
            (congrArg Subtype.val (H.apply_one _)))) rfl }
    obtain ⟨v, hv⟩ := hsurj w
    have h₆ : z' = 0 := by
      rw [← hw]
      exact (exact_inclusion_projection W (j + 1) w).2 ⟨v, hv⟩
    change z = 0
    rw [← hz', h₆, map_zero]
  obtain ⟨y, hy⟩ := (exact_inclusion_projection V (j + 1) x).1 hrel
  have := contractible_capSet p
  have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
    (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < j + 1 + 1)) 0 zero_le_one)
  obtain ⟨c₀, ⟨H₁⟩⟩ := id_nullhomotopic (capSet p)
  let incl : C(capSet p, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hH : incl.Homotopic (ContinuousMap.const _ s₀) := by
    refine ContinuousMap.Homotopic.trans (g := ContinuousMap.const _ c₀.1) ?_
      ⟨(PathConnectedSpace.somePath c₀.1 s₀).toHomotopyConst⟩
    exact (ContinuousMap.Homotopic.refl incl).comp ⟨H₁⟩
  obtain ⟨H⟩ := hH
  let r : C(V, Z × S) := ⟨fun q => (q.1.1.1, q.1.2), by fun_prop⟩
  have hir : (Chains.inclusion V).Homotopic
      ((ContinuousMap.prodMap ((ContinuousMap.id Z).prodMk (ContinuousMap.const Z s₀))
        (ContinuousMap.id S)).comp r) := by
    have hHc : Continuous fun w : I × V => H (w.1, ⟨w.2.1.1.2, w.2.2.2⟩) :=
      H.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _))
    exact ⟨{
      toFun := fun w => ((w.2.1.1.1, H (w.1, ⟨w.2.1.1.2, w.2.2.2⟩)), w.2.1.2)
      continuous_toFun := ((by fun_prop : Continuous fun w : I × V => w.2.1.1.1).prodMk
        hHc).prodMk (by fun_prop)
      map_zero_left := fun q => Prod.ext (Prod.ext rfl (H.apply_zero _)) rfl
      map_one_left := fun q => Prod.ext (Prod.ext rfl (H.apply_one _)) rfl }⟩
  refine ⟨Homology.map ℤ r (j + 1) y, ?_⟩
  rw [← hy, ← LinearMap.comp_apply, ← Homology.map_comp,
    ← Homology.map_eq_of_homotopic ℤ hir]
  rfl

end Fibre

theorem injective_homology_inclusion_of_subsingleton_pair {X : Type u} [TopologicalSpace X]
    (U : Set X) (n : ℕ) [Subsingleton ((pairComplex U).Homology (n + 1))] :
    Injective (Homology.map ℤ (Chains.inclusion U) n) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have h0 : (supportedComplex ℤ U).inclusion.homologyMap n
      ((subspaceMap ℤ U).homologyMap n y) = 0 :=
    (Novikov.HomotopySphere.OddSurgery.subspace_comp_inclusion U n y).trans hy
  obtain ⟨z, hz⟩ := ((supportedComplex ℤ U).shortExact.exact_left n _).1 h0
  have h1 : z = 0 := Subsingleton.elim (α := (pairComplex U).Homology (n + 1)) _ _
  rw [h1, map_zero] at hz
  exact (quasiIso_subspaceMap ℤ U n).1 (hz.symm.trans (map_zero _).symm)

section Tube

variable {E : Type u} [TopologicalSpace E] {Z : Type v} [TopologicalSpace Z] {c : ℕ}
  {t : C(Z × Ambient c, E)} {U : Set E}

def punctureProd (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) :
    (t ⁻¹' U : Set (Z × Ambient c)) ≃ₜ Z × ({0}ᶜ : Set (Ambient c)) where
  toFun p := (p.1.1, ⟨p.1.2, hpre.le p.2⟩)
  invFun q := ⟨(q.1, q.2.1), hpre.ge q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def punctureFwd (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) :
    C((t ⁻¹' U : Set (Z × Ambient c)), Z × ({0}ᶜ : Set (Ambient c))) :=
  ⟨punctureProd hpre, (punctureProd hpre).continuous⟩

def punctureBwd (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) :
    C(Z × ({0}ᶜ : Set (Ambient c)), (t ⁻¹' U : Set (Z × Ambient c))) :=
  ⟨(punctureProd hpre).symm, (punctureProd hpre).symm.continuous⟩

theorem punctureBwd_comp_fwd (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) :
    (punctureBwd hpre).comp (punctureFwd hpre) = ContinuousMap.id _ :=
  ContinuousMap.ext (punctureProd hpre).symm_apply_apply

theorem subsingleton_prodTube_pair {d : ℕ} {t : C(Z × Ambient (d + 1), E)}
    (ht : IsOpenEmbedding t) (hU : IsOpen U) (hcov : range t ∪ U = univ)
    (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) (n : ℕ) (hn : n < d + 1) :
    Subsingleton ((pairComplex U).Homology n) := by
  have : Subsingleton ((pairComplex (t ⁻¹' U)).Homology n) := by
    refine subsingleton_pair (t ⁻¹' U) n ?_ fun j hj => ?_
    · let e : Ambient (d + 1) := EuclideanSpace.single 0 1
      have he : e ≠ 0 := by
        simp [e]
      let s : C(Z × Ambient (d + 1), (t ⁻¹' U : Set (Z × Ambient (d + 1)))) :=
        ⟨fun p => ⟨(p.1, e), hpre.ge he⟩, (continuous_fst.prodMk continuous_const).subtype_mk _⟩
      refine surjective_of_section _ s ⟨?_⟩ n
      exact
        { toFun := fun w => (w.2.1, (1 - (w.1 : ℝ)) • e + (w.1 : ℝ) • w.2.2)
          continuous_toFun := by fun_prop
          map_zero_left := fun p => Prod.ext rfl (by
            change (1 - (0 : ℝ)) • e + (0 : ℝ) • p.2 = e
            rw [sub_zero, one_smul, zero_smul, add_zero])
          map_one_left := fun p => Prod.ext rfl (by
            change (1 - (1 : ℝ)) • e + (1 : ℝ) • p.2 = p.2
            rw [sub_self, zero_smul, one_smul, zero_add]) }
    · have h₁ : Injective (Homology.map ℤ
          (ContinuousMap.fst.comp (Chains.inclusion (t ⁻¹' U))) j) := by
        have e : ContinuousMap.fst.comp (Chains.inclusion (t ⁻¹' U)) =
            (prodFst Z ({0}ᶜ : Set (Ambient (d + 1)))).comp (punctureFwd hpre) := rfl
        rw [e, Homology.map_comp]
        exact (injective_fst_radial (isRadial_punctured _) (sliceInjective d) (by omega)).comp
          (injective_of_retraction _ (punctureBwd hpre)
            (punctureBwd_comp_fwd hpre ▸ ContinuousMap.Homotopic.refl _) j)
      rw [Homology.map_comp] at h₁
      exact Injective.of_comp h₁
  exact subsingleton_pair_of_excision t hU ht hcov n

theorem exists_prodTube_class (ht : IsOpenEmbedding t) (hU : IsOpen U)
    (hcov : range t ∪ U = univ) (n : ℕ) (y : Homology ℤ U n)
    (hy : Homology.map ℤ (Chains.inclusion U) n y = 0) :
    ∃ w : Homology ℤ (t ⁻¹' U : Set (Z × Ambient c)) n,
      Homology.map ℤ (Chains.inclusion (t ⁻¹' U)) n w = 0 ∧
        Homology.map ℤ (t.restrictPreimage U) n w = y := by
  let sU := (supportedComplex ℤ U).shortExact
  let sP := (supportedComplex ℤ (t ⁻¹' U)).shortExact
  have h0 : (supportedComplex ℤ U).inclusion.homologyMap n
      ((subspaceMap ℤ U).homologyMap n y) = 0 :=
    (Novikov.HomotopySphere.OddSurgery.subspace_comp_inclusion U n y).trans hy
  obtain ⟨z, hz⟩ := (sU.exact_left n _).1 h0
  obtain ⟨z', rfl⟩ := (Relative.excision ℤ t hU ht hcov (n + 1)).2 z
  obtain ⟨w, hw⟩ := subspace_surjective (t ⁻¹' U) n (sP.connecting n z')
  refine ⟨w, ?_, ?_⟩
  · have h := (sP.exact_left n _).2 ⟨z', hw.symm⟩
    exact (Novikov.HomotopySphere.OddSurgery.subspace_comp_inclusion (t ⁻¹' U) n w).symm.trans h
  · have h1 := excisionMap_connecting t U n z' w hw
    exact ((quasiIso_subspaceMap ℤ U n).1 (hz.symm.trans h1)).symm

end Tube

section Meridians

variable {E : Type u} [TopologicalSpace E] {D : Type v} [TopologicalSpace D] [DiscreteTopology D]
  {k : ℕ} {t : C((D × HandleSphere (k + 1)) × Ambient (k + 1), E)} {U : Set E}

def tubeMeridian (s₀ : HandleSphere (k + 1)) (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) (d : D) :
    C(HandleSphere (k + 1), U) where
  toFun s := ⟨t ((d, s₀), (1 / 2 : ℝ) • s.1), show ((d, s₀), (1 / 2 : ℝ) • s.1) ∈ t ⁻¹' U by
    rw [hpre]
    exact smul_ne_zero (by norm_num) (ne_zero_of_mem_unit_sphere s)⟩
  continuous_toFun :=
    (t.continuous.comp (continuous_const.prodMk
      (continuous_subtype_val.const_smul (1 / 2 : ℝ)))).subtype_mk _

theorem mem_span_tubeMeridian (hk : 1 ≤ k) (s₀ : HandleSphere (k + 1))
    (ht : IsOpenEmbedding t) (hU : IsOpen U) (hcov : range t ∪ U = univ)
    (hpre : t ⁻¹' U = {p | p.2 ≠ 0}) (y : Homology ℤ U k)
    (hy : Homology.map ℤ (Chains.inclusion U) k y = 0) :
    y ∈ Submodule.span ℤ (range fun d : D =>
      Homology.map ℤ (tubeMeridian s₀ hpre d) k (sphereClass k)) := by
  obtain ⟨w, hw, rfl⟩ := exists_prodTube_class ht hU hcov k y hy
  let S := HandleSphere (k + 1)
  let h := isRadial_punctured (k + 1)
  let inw : C((D × S) × S, (t ⁻¹' U : Set ((D × S) × Ambient (k + 1)))) :=
    (punctureBwd hpre).comp ((ContinuousMap.id _).prodMap h.fromSphere)
  let r : C((t ⁻¹' U : Set ((D × S) × Ambient (k + 1))), (D × S) × S) :=
    ((ContinuousMap.id _).prodMap h.normalize).comp (punctureFwd hpre)
  have h₁ : (inw.comp r).Homotopic (ContinuousMap.id _) := by
    have h₂ := (ContinuousMap.Homotopic.refl (ContinuousMap.id (D × S))).prodMap
      h.fromSphere_normalize
    have h₃ := (ContinuousMap.Homotopic.refl (punctureBwd hpre)).comp
      (h₂.comp (ContinuousMap.Homotopic.refl (punctureFwd hpre)))
    have e : (punctureBwd hpre).comp
        (((ContinuousMap.id (D × S)).prodMap (ContinuousMap.id _)).comp (punctureFwd hpre)) =
        ContinuousMap.id _ :=
      ContinuousMap.ext (punctureProd hpre).symm_apply_apply
    exact e ▸ h₃
  set x := Homology.map ℤ r k w with hx
  have hxw : Homology.map ℤ inw k x = w := by
    rw [hx, ← LinearMap.comp_apply, ← Homology.map_comp, Homology.map_eq_of_homotopic ℤ h₁,
      Homology.map_id, LinearMap.id_apply]
  have hfst : Homology.map ℤ (ContinuousMap.fst : C((D × S) × S, D × S)) k x = 0 := by
    have h₂ := congrArg (Homology.map ℤ
      (ContinuousMap.fst : C((D × S) × Ambient (k + 1), D × S)) k) hw
    rw [map_zero, ← hxw, ← LinearMap.comp_apply, ← Homology.map_comp, ← LinearMap.comp_apply,
      ← Homology.map_comp] at h₂
    exact h₂
  obtain ⟨u, hu⟩ := mem_range_fibre hk s₀ x hfst
  let φ : C(D × S, U) := (t.restrictPreimage U).comp (inw.comp
    (ContinuousMap.prodMap ((ContinuousMap.id D).prodMk (ContinuousMap.const D s₀))
      (ContinuousMap.id S)))
  have hφ : Homology.map ℤ (t.restrictPreimage U) k w = Homology.map ℤ φ k u := by
    rw [← hxw, ← hu]
    simp only [φ, Homology.map_comp, LinearMap.comp_apply]
    rfl
  rw [hφ]
  have hsl : ∀ d, φ.comp (sliceMap d) = tubeMeridian s₀ hpre d := fun d => rfl
  refine Submodule.span_induction (p := fun v _ => Homology.map ℤ φ k v ∈ Submodule.span ℤ
    (range fun d : D => Homology.map ℤ (tubeMeridian s₀ hpre d) k (sphereClass k)))
    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun n a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ _ ha)
    (mem_span_slices k u)
  intro v hv
  obtain ⟨d, z, rfl⟩ := mem_iUnion.1 hv
  obtain ⟨n, rfl⟩ := exists_zsmul_sphereClass_of_pos hk z
  rw [← LinearMap.comp_apply, ← Homology.map_comp, hsl, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)

end Meridians

end Novikov.WallSurgery.Odd
