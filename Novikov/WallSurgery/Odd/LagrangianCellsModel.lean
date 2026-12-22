module

public import Novikov.WallSurgery.Odd.LagrangianSetup
public import Novikov.WallSurgery.Odd.TubeModel
public import Novikov.WallSurgery.Odd.SurgeryHomology

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (HandleSphere)
open Novikov.HomotopySphere.OddSurgery (Ambient pairComplex homologyHom prodFst
  injective_of_retraction surjective_of_section subsingleton_pair subsingleton_pair_of_excision
  surjective_of_subsingleton_pair capSet contractible_capSet pole pole_ne_neg bandSet equator
  bandNormalize equator_bandNormalize injective_fst_of_equiv isRadial_punctured)
open Novikov.WallSurgery.Even (sphereClass)

universe u v

theorem finite_handleSphere_one : Finite (HandleSphere 1) := by
  have h : ∀ x : HandleSphere 1, x = pole 0 ∨ x = -pole 0 := by
    intro x
    have e : (x : Ambient 1) = EuclideanSpace.single 0 ((x : Ambient 1) 0) := by
      ext i
      rw [Subsingleton.elim i 0]
      simp
    have hn : ‖(x : Ambient 1)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rw [e, PiLp.norm_single, Real.norm_eq_abs] at hn
    rcases (abs_eq zero_le_one).1 hn with h | h
    · refine Or.inl (Subtype.ext ?_)
      rw [e, h]
      rfl
    · refine Or.inr (Subtype.ext ?_)
      rw [e, h]
      change EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) = -EuclideanSpace.single 0 1
      ext i
      rw [Subsingleton.elim i 0]
      simp
  have : (univ : Set (HandleSphere 1)).Finite :=
    ((finite_singleton (-pole 0)).insert (pole 0)).subset fun x _ => by
      rcases h x with h | h
      · exact Or.inl h
      · exact Or.inr h
  exact finite_univ_iff.1 this

theorem injective_fst_of_subsingleton (a : ℕ) :
    ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
      (∀ p, p + a = n → Subsingleton (Homology ℤ X p)) →
      Injective (homologyHom (prodFst X (HandleSphere (a + 1))) n) := by
  induction a with
  | zero =>
    intro X _ n h
    have := finite_handleSphere_one
    have : Subsingleton (Homology ℤ (HandleSphere 1 × X) n) :=
      subsingleton_homology_discrete_prod n (h n rfl)
    have : Subsingleton (Homology ℤ (X × HandleSphere 1) n) :=
      (injective_of_retraction (ContinuousMap.prodSwap : C(X × HandleSphere 1, HandleSphere 1 × X))
        ContinuousMap.prodSwap (ContinuousMap.Homotopic.refl _) n).subsingleton
    exact Function.injective_of_subsingleton _
  | succ m ih =>
    intro X _ j h
    let S := HandleSphere (m + 2)
    let north : S := pole (m + 1)
    let U : Set (X × S) := univ ×ˢ capSet north
    let B := capSet (-north)
    let f : C(X × B, X × S) :=
      (ContinuousMap.id X).prodMap ⟨Subtype.val, continuous_subtype_val⟩
    have hU : IsOpen U := isOpen_univ.prod isOpen_compl_singleton
    have hf : IsOpenEmbedding f :=
      IsOpenEmbedding.id.prodMap (isOpen_compl_singleton.isOpenEmbedding_subtypeVal)
    have hn : north ≠ -north := pole_ne_neg (m + 1)
    have hcover : range f ∪ U = univ := by
      refine eq_univ_of_forall fun z => ?_
      by_cases h : z.2 = north
      · exact Or.inl ⟨(z.1, ⟨z.2, h ▸ hn⟩), rfl⟩
      · exact Or.inr ⟨mem_univ _, h⟩
    have : ContractibleSpace B := contractible_capSet _
    have : ContractibleSpace (capSet north) := contractible_capSet _
    let band : C(bandSet (m + 1), B) :=
      ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    let P : Set (X × B) := f ⁻¹' U
    have hP : ∀ z : X × B, z ∈ P ↔ z.2.1 ≠ north := fun z =>
      ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    let θ : C(X × bandSet (m + 1), P) :=
      ⟨fun z => ⟨(z.1, band z.2), (hP _).2 z.2.2.1⟩, by
        exact (continuous_fst.prodMk (band.continuous.comp continuous_snd)).subtype_mk _⟩
    let θ' : C(P, X × bandSet (m + 1)) :=
      ⟨fun z => (z.1.1, ⟨z.1.2.1, (hP _).1 z.2, z.1.2.2⟩), by
        refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)
        exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)⟩
    have hθ : θ.comp θ' = ContinuousMap.id P := by
      ext1 z
      apply Subtype.ext
      rfl
    have hrel : Subsingleton ((pairComplex P).Homology j) := by
      refine subsingleton_pair P j ?_ fun i hi => ?_
      · have hq : ∃ q : B, q.1 ≠ north := by
          let s : HandleSphere (m + 1) := pole m
          exact ⟨band (equator (m + 1) s), (equator (m + 1) s).2.1⟩
        obtain ⟨q, hq⟩ := hq
        intro a
        let sec : C(X, P) := ⟨fun x => ⟨(x, q), (hP _).2 hq⟩,
          (continuous_id.prodMk continuous_const).subtype_mk _⟩
        have hsec : ((Chains.inclusion P).comp sec).comp (prodFst X B) |>.Homotopic
            (ContinuousMap.id (X × B)) := by
          obtain ⟨y, hy⟩ := id_nullhomotopic B
          have h1 : (ContinuousMap.const B q).Homotopic (ContinuousMap.id B) := by
            have h2 : (ContinuousMap.const B q).Homotopic (ContinuousMap.const B y) := by
              have := hy.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const B q))
              exact this
            exact h2.trans hy.symm
          exact (ContinuousMap.Homotopic.refl (prodFst X B)).prodMk
            (h1.comp (ContinuousMap.Homotopic.refl ⟨Prod.snd, continuous_snd⟩))
        refine ⟨homologyHom sec j (homologyHom (prodFst X B) j a), ?_⟩
        rw [Novikov.HomotopySphere.OddSurgery.homologyHom_comp_apply,
          Novikov.HomotopySphere.OddSurgery.homologyHom_comp_apply,
          Novikov.HomotopySphere.OddSurgery.homologyHom_congr hsec,
          Novikov.HomotopySphere.OddSurgery.homologyHom_id_apply]
      · have h1 : Injective (homologyHom (prodFst X (bandSet (m + 1))) i) :=
          injective_fst_of_equiv (bandNormalize (m + 1)) (equator (m + 1))
            (equator_bandNormalize (m + 1)) i (ih X i fun p hp => h p (by omega))
        have h2 : Injective (homologyHom ((prodFst X B).comp (Chains.inclusion P)) i) := by
          have e : ((prodFst X B).comp (Chains.inclusion P)).comp θ =
              prodFst X (bandSet (m + 1)) := rfl
          have hs : Surjective (homologyHom θ i) :=
            surjective_of_section θ θ' (hθ ▸ ContinuousMap.Homotopic.refl _) i
          intro a b hab
          obtain ⟨a, rfl⟩ := hs a
          obtain ⟨b, rfl⟩ := hs b
          rw [Novikov.HomotopySphere.OddSurgery.homologyHom_comp_apply,
            Novikov.HomotopySphere.OddSurgery.homologyHom_comp_apply, e] at hab
          rw [h1 hab]
        intro a b hab
        refine h2 ?_
        rw [← Novikov.HomotopySphere.OddSurgery.homologyHom_comp_apply,
          ← Novikov.HomotopySphere.OddSurgery.homologyHom_comp_apply, hab]
    have : Subsingleton ((pairComplex (f ⁻¹' U)).Homology j) := hrel
    have := subsingleton_pair_of_excision f hU hf hcover j
    have hsurj := surjective_of_subsingleton_pair U j
    let N' : capSet north := Classical.choice inferInstance
    let slice : C(X, X × S) := (ContinuousMap.id X).prodMk (ContinuousMap.const X N'.1)
    have hslice : Surjective (homologyHom slice j) := by
      intro a
      obtain ⟨b, rfl⟩ := hsurj a
      let ρ : C(U, X) := ⟨fun z => z.1.1, by fun_prop⟩
      refine ⟨homologyHom ρ j b, ?_⟩
      rw [Novikov.HomotopySphere.OddSurgery.homologyHom_comp_apply]
      refine Novikov.HomotopySphere.OddSurgery.homologyHom_congr ?_ j b
      obtain ⟨y, hy⟩ := id_nullhomotopic (capSet north)
      have h1 : (ContinuousMap.const (capSet north) N').Homotopic
          (ContinuousMap.id (capSet north)) := by
        have h2 : (ContinuousMap.const (capSet north) N').Homotopic
            (ContinuousMap.const (capSet north) y) := by
          have := hy.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const (capSet north) N'))
          exact this
        exact h2.trans hy.symm
      let τ : C(U, capSet north) := ⟨fun z => ⟨z.1.2, z.2.2⟩, by
        exact (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
      let κ : C(X × capSet north, X × S) :=
        (ContinuousMap.id X).prodMap ⟨Subtype.val, continuous_subtype_val⟩
      exact (ContinuousMap.Homotopic.refl κ).comp
        ((ContinuousMap.Homotopic.refl ρ).prodMk (h1.comp (ContinuousMap.Homotopic.refl τ)))
    intro a b hab
    obtain ⟨a, rfl⟩ := hslice a
    obtain ⟨b, rfl⟩ := hslice b
    rw [Novikov.HomotopySphere.OddSurgery.homologyHom_comp_apply,
      Novikov.HomotopySphere.OddSurgery.homologyHom_comp_apply,
      show (prodFst X S).comp slice = ContinuousMap.id X from rfl,
      Novikov.HomotopySphere.OddSurgery.homologyHom_id_apply,
      Novikov.HomotopySphere.OddSurgery.homologyHom_id_apply] at hab
    rw [hab]

section Chains

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_chain_of_mem_supportedIn (A : Set X) {n : ℕ} {u : Chains ℤ X n}
    (h : u ∈ supportedIn ℤ A n) : ∃ v, push ℤ (Chains.inclusion A) n v = u := by
  have e := map_supportedIn ℤ (A := (univ : Set A)) (Chains.inclusion A) IsInducing.subtypeVal (n := n)
  have hA : Chains.inclusion A '' (univ : Set A) = A := by
    rw [image_univ]
    exact Subtype.range_val
  rw [hA] at e
  rw [← e] at h
  obtain ⟨v, -, hv⟩ := h
  exact ⟨v, hv⟩

theorem push_inclusion_mem_supportedIn (A : Set X) (n : ℕ) (v : Chains ℤ A n) :
    push ℤ (Chains.inclusion A) n v ∈ supportedIn ℤ A n :=
  push_supportedIn ℤ (Chains.inclusion A) (A := (univ : Set A)) (fun x _ => x.2) n
    (mem_supportedIn_univ v)

theorem mem_cycles_of_push {f : C(X, Y)} (hf : Injective f) {n : ℕ} {c : Chains ℤ X n}
    (h : push ℤ f n c ∈ (singularComplex ℤ Y).cycles n) : c ∈ (singularComplex ℤ X).cycles n := by
  cases n with
  | zero => exact trivial
  | succ m =>
    have e : boundary ℤ m c = 0 := by
      refine push_injective f hf m (Eq.trans ?_ (map_zero (push ℤ f m)).symm)
      exact (push_boundary ℤ f m c).trans
        ((OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).1 h)
    exact e

theorem exists_boundary_of_injective (f : C(X, Y)) {n : ℕ}
    (hf : Injective (Homology.map ℤ f n)) {c : Chains ℤ X n}
    (hc : c ∈ (singularComplex ℤ X).cycles n) {w : Chains ℤ Y (n + 1)}
    (h : boundary ℤ n w = push ℤ f n c) : ∃ e, boundary ℤ n e = c := by
  have h₁ : Homology.map ℤ f n ((singularComplex ℤ X).cycleClass c hc) = 0 := by
    refine (ChainMap.homologyMap_cycleClass (inducedMap ℤ f) hc).trans ?_
    exact ((singularComplex ℤ Y).cycleClass_eq_zero_iff _).2 ⟨w, h⟩
  have h₂ : (singularComplex ℤ X).cycleClass c hc = 0 := hf (h₁.trans (map_zero _).symm)
  exact ((singularComplex ℤ X).cycleClass_eq_zero_iff hc).1 h₂

theorem exists_add_boundary_of_surjective (f : C(X, Y)) {n : ℕ}
    (hf : Surjective (Homology.map ℤ f n)) {x : Chains ℤ Y n}
    (hx : x ∈ (singularComplex ℤ Y).cycles n) :
    ∃ a : Chains ℤ X n, a ∈ (singularComplex ℤ X).cycles n ∧
      ∃ w : Chains ℤ Y (n + 1), x = push ℤ f n a + boundary ℤ n w := by
  obtain ⟨y, hy⟩ := hf ((singularComplex ℤ Y).cycleClass x hx)
  obtain ⟨a, ha, rfl⟩ := (singularComplex ℤ X).exists_representative n y
  refine ⟨a, ha, ?_⟩
  have h : (singularComplex ℤ Y).cycleClass (push ℤ f n a)
      ((inducedMap ℤ f).maps_cycles ha) = (singularComplex ℤ Y).cycleClass x hx :=
    (ChainMap.homologyMap_cycleClass (inducedMap ℤ f) ha).symm.trans hy
  obtain ⟨w, hw⟩ : ∃ w : Chains ℤ Y (n + 1), boundary ℤ n w = push ℤ f n a - x :=
    ((singularComplex ℤ Y).cycleClass_eq_iff _ hx).1 h
  refine ⟨-w, ?_⟩
  rw [map_neg, hw, neg_sub, add_sub_cancel]

theorem exists_excision_representative (t : C(X, Y)) {V : Set Y} (hV : IsOpen V)
    (ht : IsOpenEmbedding t) (hc : range t ∪ V = univ) {n : ℕ} {x : Chains ℤ Y (n + 1)}
    (hx : boundary ℤ n x ∈ supportedIn ℤ V n) :
    ∃ y : Chains ℤ X (n + 1), boundary ℤ n y ∈ supportedIn ℤ (t ⁻¹' V) n ∧
      ∃ w, ∃ u ∈ supportedIn ℤ V (n + 1),
        x = push ℤ t (n + 1) y + boundary ℤ (n + 1) w + u := by
  let B := supportedComplex ℤ V
  let C := supportedComplex ℤ (t ⁻¹' V)
  have hxc : B.projection.f (n + 1) x ∈ B.quotientComplex.cycles (n + 1) :=
    B.projection_mem_cycles.2 hx
  obtain ⟨z, hz⟩ := (Relative.excision ℤ t hV ht hc (n + 1)).2
    (B.quotientComplex.cycleClass _ hxc)
  obtain ⟨y', hy', rfl⟩ := C.quotientComplex.exists_representative (n + 1) z
  obtain ⟨y, rfl⟩ := C.shortExact.surjective (n + 1) y'
  refine ⟨y, C.projection_mem_cycles.1 hy', ?_⟩
  have h : B.quotientComplex.cycleClass (B.projection.f (n + 1) (push ℤ t (n + 1) y))
      ((Relative.inducedMap ℤ (t ⁻¹' V) V t fun _ h => h).maps_cycles hy') =
      B.quotientComplex.cycleClass _ hxc :=
    (ChainMap.homologyMap_cycleClass _ hy').symm.trans hz
  have h' := (B.quotientComplex.cycleClass_eq_iff _ hxc).1 h
  have h'' : B.projection.f (n + 1) (push ℤ t (n + 1) y - x) ∈
      B.quotientComplex.boundaries (n + 1) :=
    Eq.mp (congrArg (fun z => z ∈ B.quotientComplex.boundaries (n + 1))
      (map_sub (B.projection.f (n + 1)) (push ℤ t (n + 1) y) x).symm) h'
  obtain ⟨w, hw⟩ : ∃ w : Chains ℤ Y (n + 1 + 1),
      push ℤ t (n + 1) y - x - boundary ℤ (n + 1) w ∈ supportedIn ℤ V (n + 1) :=
    B.projection_mem_boundaries.1 h''
  refine ⟨-w, x - push ℤ t (n + 1) y - boundary ℤ (n + 1) (-w), ?_, by abel⟩
  have e : x - push ℤ t (n + 1) y - boundary ℤ (n + 1) (-w) =
      -(push ℤ t (n + 1) y - x - boundary ℤ (n + 1) w) := by
    rw [map_neg]
    abel
  rw [e]
  exact Submodule.neg_mem _ hw

theorem exists_boundary_of_excision (t : C(X, Y)) {V : Set Y} (hV : IsOpen V)
    (ht : IsOpenEmbedding t) (hc : range t ∪ V = univ) {n : ℕ} {y : Chains ℤ X (n + 1)}
    (hy : boundary ℤ n y ∈ supportedIn ℤ (t ⁻¹' V) n) {w : Chains ℤ Y (n + 1 + 1)}
    {u : Chains ℤ Y (n + 1)} (hu : u ∈ supportedIn ℤ V (n + 1))
    (h : push ℤ t (n + 1) y = boundary ℤ (n + 1) w + u) :
    ∃ w', ∃ u' ∈ supportedIn ℤ (t ⁻¹' V) (n + 1), y = boundary ℤ (n + 1) w' + u' := by
  let B := supportedComplex ℤ V
  let C := supportedComplex ℤ (t ⁻¹' V)
  have hyc : C.projection.f (n + 1) y ∈ C.quotientComplex.cycles (n + 1) :=
    C.projection_mem_cycles.2 hy
  have h₁ : (Relative.inducedMap ℤ (t ⁻¹' V) V t fun _ h => h).homologyMap (n + 1)
      (C.quotientComplex.cycleClass _ hyc) = 0 := by
    refine (ChainMap.homologyMap_cycleClass _ hyc).trans ?_
    refine (B.quotientComplex.cycleClass_eq_zero_iff _).2 ?_
    refine B.projection_mem_boundaries.2 ⟨w, ?_⟩
    change push ℤ t (n + 1) y - boundary ℤ (n + 1) w ∈ supportedIn ℤ V (n + 1)
    rw [h, add_sub_cancel_left]
    exact hu
  have h₂ : C.quotientComplex.cycleClass _ hyc = 0 :=
    (Relative.excision ℤ t hV ht hc (n + 1)).1 (h₁.trans (map_zero _).symm)
  obtain ⟨w', hw'⟩ := C.projection_mem_boundaries.1
    ((C.quotientComplex.cycleClass_eq_zero_iff hyc).1 h₂)
  exact ⟨w', y - boundary ℤ (n + 1) w', hw', by abel⟩

end Chains

section Spheres

variable {k : ℕ}

theorem sphereChain_spec (k : ℕ) :
    ∃ h : sphereChain k ∈ (singularComplex ℤ (HandleSphere (k + 1))).cycles k,
      (singularComplex ℤ (HandleSphere (k + 1))).cycleClass (sphereChain k) h =
        sphereClass k := by
  refine Classical.epsilon_spec (p := fun c =>
    ∃ h : c ∈ (singularComplex ℤ (HandleSphere (k + 1))).cycles k,
      (singularComplex ℤ (HandleSphere (k + 1))).cycleClass c h = sphereClass k) ?_
  obtain ⟨c, h, e⟩ := (singularComplex ℤ (HandleSphere (k + 1))).exists_representative k
    (sphereClass k)
  exact ⟨c, h, e⟩

theorem map_sphereClass_eq_cycleClass {Z : Type*} [TopologicalSpace Z]
    (g : C(HandleSphere (k + 1), Z)) :
    Homology.map ℤ g k (sphereClass k) =
      (singularComplex ℤ Z).cycleClass (push ℤ g k (sphereChain k))
        ((inducedMap ℤ g).maps_cycles (sphereChain_spec k).1) := by
  obtain ⟨h, e⟩ := sphereChain_spec k
  exact (congrArg (Homology.map ℤ g k) e.symm).trans
    (ChainMap.homologyMap_cycleClass (inducedMap ℤ g) h)

theorem boundary_discChain (hk : 1 ≤ k) :
    boundary ℤ k (discChain k) = push ℤ (meridian k) k (sphereChain k) := by
  refine Classical.epsilon_spec (p := fun τ =>
    boundary ℤ k τ = push ℤ (meridian k) k (sphereChain k)) ?_
  have h₀ : Homology.map ℤ (meridian k) k (sphereClass k) = 0 := by
    let c : C(EuclideanSpace ℝ (Fin (k + 1)),
        HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
      (ContinuousMap.const _ (basePoint k)).prodMk (ContinuousMap.id _)
    let i : C(HandleSphere (k + 1), EuclideanSpace ℝ (Fin (k + 1))) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    have e : meridian k = c.comp i := rfl
    have : Subsingleton (Homology ℤ (EuclideanSpace ℝ (Fin (k + 1))) k) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact subsingleton_of_contractible ℤ m
    rw [e, Homology.map_comp, LinearMap.comp_apply,
      Subsingleton.elim (Homology.map ℤ i k (sphereClass k)) 0, map_zero]
  rw [map_sphereClass_eq_cycleClass] at h₀
  exact ((singularComplex ℤ _).cycleClass_eq_zero_iff _).1 h₀

theorem boundary_collarChain (k : ℕ) :
    boundary ℤ k (collarChain k) =
      push ℤ (parallel k) k (sphereChain k) - push ℤ (coreSphere k) k (sphereChain k) := by
  refine Classical.epsilon_spec (p := fun τ => boundary ℤ k τ =
    push ℤ (parallel k) k (sphereChain k) - push ℤ (coreSphere k) k (sphereChain k)) ?_
  have h : (parallel k).Homotopic (coreSphere k) := by
    refine ⟨{
      toFun := fun w => (w.2, (1 - (w.1 : ℝ)) • (basePoint k).1)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Prod.ext rfl ?_
      map_one_left := fun z => Prod.ext rfl ?_ }⟩
    · change (1 - (0 : ℝ)) • (basePoint k).1 = (basePoint k).1
      rw [sub_zero, one_smul]
    · change (1 - (1 : ℝ)) • (basePoint k).1 = 0
      rw [sub_self, zero_smul]
  have h₁ := LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ h k) (sphereClass k)
  rw [map_sphereClass_eq_cycleClass, map_sphereClass_eq_cycleClass] at h₁
  exact ((singularComplex ℤ _).cycleClass_eq_iff _ _).1 h₁

end Spheres

section Model

variable {D : Type} [TopologicalSpace D] [DiscreteTopology D] {k : ℕ}
  {A : Set ((D × HandleSphere (k + 1)) × Ambient (k + 1))}

def modelMap (d : D) : C(HandleSphere (k + 1) × Ambient (k + 1),
    (D × HandleSphere (k + 1)) × Ambient (k + 1)) :=
  ⟨fun p => ((d, p.1), p.2), by fun_prop⟩

def modelDisc (d : D) : Chains ℤ ((D × HandleSphere (k + 1)) × Ambient (k + 1)) (k + 1) :=
  push ℤ (modelMap d) (k + 1) (discChain k)

theorem subsingleton_homology_modelCore (hk : 2 ≤ k) (p : ℕ) (h₀ : p ≠ 0) (h₁ : p ≠ k) :
    Subsingleton (Homology ℤ (D × HandleSphere (k + 1)) p) := by
  refine subsingleton_homology_discrete_prod p ?_
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact Novikov.HomotopySphere.subsingleton_homology_sphere m j (by omega)

omit [DiscreteTopology D] in
theorem isOpen_model (hA : ∀ p, p ∈ A ↔ p.2 ≠ 0) : IsOpen A := by
  have e : A = Prod.snd ⁻¹' ({0}ᶜ : Set (Ambient (k + 1))) := Set.ext hA
  rw [e]
  exact isOpen_compl_singleton.preimage continuous_snd

omit [DiscreteTopology D] in
theorem surjective_model (hA : ∀ p, p ∈ A ↔ p.2 ≠ 0) (n : ℕ) :
    Surjective (Homology.map ℤ (Chains.inclusion A) n) := by
  let e : Ambient (k + 1) := EuclideanSpace.single 0 1
  have he : e ≠ 0 := by
    simp [e]
  let s : C((D × HandleSphere (k + 1)) × Ambient (k + 1), A) :=
    ⟨fun p => ⟨(p.1, e), (hA _).2 he⟩, (continuous_fst.prodMk continuous_const).subtype_mk _⟩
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

omit [DiscreteTopology D] in
theorem injective_model (hA : ∀ p, p ∈ A ↔ p.2 ≠ 0) (n : ℕ)
    (h : ∀ p, p + k = n → Subsingleton (Homology ℤ (D × HandleSphere (k + 1)) p)) :
    Injective (Homology.map ℤ (Chains.inclusion A) n) := by
  have hpre : (ContinuousMap.id ((D × HandleSphere (k + 1)) × Ambient (k + 1))) ⁻¹' A =
      {p | p.2 ≠ 0} := Set.ext hA
  let Z := D × HandleSphere (k + 1)
  have h₀ : Injective (homologyHom (prodFst Z ({0}ᶜ : Set (Ambient (k + 1)))) n) :=
    injective_fst_of_equiv (isRadial_punctured (k + 1)).normalize
      (isRadial_punctured (k + 1)).fromSphere (isRadial_punctured (k + 1)).fromSphere_normalize n
      (injective_fst_of_subsingleton k Z n h)
  have h₁ : Injective (Homology.map ℤ (ContinuousMap.fst.comp (Chains.inclusion A)) n) := by
    let q : C(A, ((ContinuousMap.id (Z × Ambient (k + 1))) ⁻¹' A :
        Set (Z × Ambient (k + 1)))) := ⟨fun x => ⟨x.1, x.2⟩, continuous_subtype_val.subtype_mk _⟩
    let q' : C(((ContinuousMap.id (Z × Ambient (k + 1))) ⁻¹' A : Set (Z × Ambient (k + 1))), A) :=
      ⟨fun x => ⟨x.1, x.2⟩, continuous_subtype_val.subtype_mk _⟩
    have e : ContinuousMap.fst.comp (Chains.inclusion A) =
        (prodFst Z ({0}ᶜ : Set (Ambient (k + 1)))).comp ((punctureFwd hpre).comp q) := rfl
    rw [e, Homology.map_comp, Homology.map_comp]
    refine h₀.comp ((injective_of_retraction _ (punctureBwd hpre)
      (punctureBwd_comp_fwd hpre ▸ ContinuousMap.Homotopic.refl _) n).comp ?_)
    exact injective_of_retraction q q' (ContinuousMap.Homotopic.refl _) n
  rw [Homology.map_comp] at h₁
  exact Injective.of_comp h₁

theorem model_exists_exterior (hk : 2 ≤ k) (hA : ∀ p, p ∈ A ↔ p.2 ≠ 0) (q : ℕ) (hq : q ≠ k)
    (hq' : q + 1 ≠ 2 * k + 1)
    (x : Chains ℤ ((D × HandleSphere (k + 1)) × Ambient (k + 1)) (q + 1))
    (hx : boundary ℤ q x ∈ supportedIn ℤ A q) :
    ∃ w, ∃ u ∈ supportedIn ℤ A (q + 1), x = boundary ℤ (q + 1) w + u := by
  obtain ⟨c, hc⟩ := exists_chain_of_mem_supportedIn A hx
  have hcc : c ∈ (singularComplex ℤ A).cycles q := by
    refine mem_cycles_of_push (f := Chains.inclusion A) Subtype.val_injective ?_
    rw [hc]
    exact (singularComplex ℤ _).d_mem_cycles q x
  have hinj := injective_model hA q fun p hp =>
    subsingleton_homology_modelCore hk p (by omega) (by omega)
  obtain ⟨e, he⟩ := exists_boundary_of_injective (Chains.inclusion A) hinj hcc (w := x) hc.symm
  have hz : x - push ℤ (Chains.inclusion A) (q + 1) e ∈
      (singularComplex ℤ _).cycles (q + 1) := by
    refine (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 ?_
    change boundary ℤ q (x - push ℤ (Chains.inclusion A) (q + 1) e) = 0
    rw [map_sub, ← push_boundary, he, hc, sub_self]
  obtain ⟨a, -, w, hw⟩ := exists_add_boundary_of_surjective (Chains.inclusion A)
    (surjective_model hA (q + 1)) hz
  refine ⟨w, push ℤ (Chains.inclusion A) (q + 1) e + push ℤ (Chains.inclusion A) (q + 1) a,
    add_mem (push_inclusion_mem_supportedIn A _ e) (push_inclusion_mem_supportedIn A _ a), ?_⟩
  refine (show x = (x - push ℤ (Chains.inclusion A) (q + 1) e) +
    push ℤ (Chains.inclusion A) (q + 1) e by abel).trans ?_
  refine (congrArg (fun y => y + push ℤ (Chains.inclusion A) (q + 1) e) hw).trans ?_
  abel

def modelMeridian (hA : ∀ p, p ∈ A ↔ p.2 ≠ 0) (d : D) : C(HandleSphere (k + 1), A) :=
  ⟨fun s => ⟨modelMap d (meridian k s),
    (hA _).2 (ne_zero_of_mem_unit_sphere s)⟩,
    ((modelMap d).continuous.comp (meridian k).continuous).subtype_mk _⟩

omit [DiscreteTopology D] in
theorem boundary_modelDisc (hk : 1 ≤ k) (hA : ∀ p, p ∈ A ↔ p.2 ≠ 0) (d : D) :
    boundary ℤ k (modelDisc (k := k) d) =
      push ℤ (Chains.inclusion A) k (push ℤ (modelMeridian hA d) k (sphereChain k)) := by
  rw [modelDisc, ← push_boundary, boundary_discChain hk, push_comp, push_comp]
  rfl

theorem model_exists_disc (hk : 2 ≤ k) (hA : ∀ p, p ∈ A ↔ p.2 ≠ 0)
    (x : Chains ℤ ((D × HandleSphere (k + 1)) × Ambient (k + 1)) (k + 1))
    (hx : boundary ℤ k x ∈ supportedIn ℤ A k) :
    ∃ n : D →₀ ℤ, ∃ w, ∃ u ∈ supportedIn ℤ A (k + 1),
      x = n.sum (fun d m => m • modelDisc d) + boundary ℤ (k + 1) w + u := by
  have hpre : (ContinuousMap.id ((D × HandleSphere (k + 1)) × Ambient (k + 1))) ⁻¹' A =
      {p | p.2 ≠ 0} := Set.ext hA
  obtain ⟨c, hc⟩ := exists_chain_of_mem_supportedIn A hx
  have hcc : c ∈ (singularComplex ℤ A).cycles k := by
    refine mem_cycles_of_push (f := Chains.inclusion A) Subtype.val_injective ?_
    rw [hc]
    exact (singularComplex ℤ _).d_mem_cycles k x
  have hy : Homology.map ℤ (Chains.inclusion A) k ((singularComplex ℤ A).cycleClass c hcc) = 0 := by
    refine (ChainMap.homologyMap_cycleClass (inducedMap ℤ (Chains.inclusion A)) hcc).trans ?_
    exact ((singularComplex ℤ _).cycleClass_eq_zero_iff _).2 ⟨x, hc.symm⟩
  have hspan := mem_span_tubeMeridian (t := ContinuousMap.id _) (U := A) (by omega : 1 ≤ k)
    (basePoint k) IsOpenEmbedding.id (isOpen_model hA)
    (by rw [ContinuousMap.coe_id, range_id, univ_union]) hpre _ hy
  have hμ : ∀ d : D, Homology.map ℤ (tubeMeridian (basePoint k) hpre d) k (sphereClass k) =
      Homology.map ℤ (modelMeridian hA d) k (sphereClass k) := by
    intro d
    have h : (tubeMeridian (basePoint k) hpre d).Homotopic (modelMeridian hA d) := by
      have hne : ∀ w : unitInterval × HandleSphere (k + 1),
          ((1 / 2 : ℝ) + (w.1 : ℝ) / 2) • (w.2 : Ambient (k + 1)) ≠ 0 := fun w =>
        smul_ne_zero (by
          have := w.1.2.1
          positivity) (ne_zero_of_mem_unit_sphere w.2)
      refine ⟨{
        toFun := fun w => ⟨((d, basePoint k), ((1 / 2 : ℝ) + (w.1 : ℝ) / 2) • w.2.1),
          (hA _).2 (hne w)⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun s => Subtype.ext (Prod.ext rfl ?_)
        map_one_left := fun s => Subtype.ext (Prod.ext rfl ?_) }⟩
      · change ((1 / 2 : ℝ) + (0 : ℝ) / 2) • (s : Ambient (k + 1)) = (1 / 2 : ℝ) • s.1
        rw [zero_div, add_zero]
      · change ((1 / 2 : ℝ) + (1 : ℝ) / 2) • (s : Ambient (k + 1)) = s.1
        rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
    exact LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ h k) (sphereClass k)
  simp only [hμ] at hspan
  obtain ⟨n, hn⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hspan
  let c' : Chains ℤ A k := n.sum fun d m => m • push ℤ (modelMeridian hA d) k (sphereChain k)
  have hc' : c' ∈ (singularComplex ℤ A).cycles k :=
    Submodule.sum_mem _ fun d _ => zsmul_mem
      ((inducedMap ℤ (modelMeridian hA d)).maps_cycles (sphereChain_spec k).1) _
  have hclass : (singularComplex ℤ A).cycleClass c' hc' =
      (singularComplex ℤ A).cycleClass c hcc := by
    rw [← hn]
    have e : (⟨c', hc'⟩ : (singularComplex ℤ A).cycles k) =
        n.sum fun d m => m • ⟨push ℤ (modelMeridian hA d) k (sphereChain k),
          (inducedMap ℤ (modelMeridian hA d)).maps_cycles (sphereChain_spec k).1⟩ := by
      refine Subtype.ext ?_
      refine Eq.symm ?_
      refine (map_finsuppSum ((singularComplex ℤ A).cycles k).subtype n _).trans ?_
      exact Finsupp.sum_congr fun _ _ => rfl
    change (singularComplex ℤ A).quotientMap k ⟨c', hc'⟩ = _
    rw [e, map_finsuppSum]
    refine Finsupp.sum_congr fun d _ => ?_
    rw [map_zsmul, map_sphereClass_eq_cycleClass]
    rfl
  obtain ⟨e, he⟩ : ∃ e : Chains ℤ A (k + 1), boundary ℤ k e = c - c' :=
    ((singularComplex ℤ A).cycleClass_eq_iff hcc hc').1 hclass.symm
  have hsum : boundary ℤ k (n.sum fun d m => m • modelDisc d) =
      push ℤ (Chains.inclusion A) k c' := by
    rw [map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun d _ => ?_
    rw [map_zsmul, map_zsmul, boundary_modelDisc (by omega) hA]
  have hz : x - n.sum (fun d m => m • modelDisc d) - push ℤ (Chains.inclusion A) (k + 1) e ∈
      (singularComplex ℤ _).cycles (k + 1) := by
    refine (OAI.Topology.SingularHomology.Complex.mem_cycles_succ _ _ _).2 ?_
    change boundary ℤ k (x - n.sum (fun d m => m • modelDisc d) -
      push ℤ (Chains.inclusion A) (k + 1) e) = 0
    rw [map_sub, map_sub, ← push_boundary, he, map_sub, hc, hsum, sub_self]
  obtain ⟨a, -, w, hw⟩ := exists_add_boundary_of_surjective (Chains.inclusion A)
    (surjective_model hA (k + 1)) hz
  refine ⟨n, w, push ℤ (Chains.inclusion A) (k + 1) e + push ℤ (Chains.inclusion A) (k + 1) a,
    add_mem (push_inclusion_mem_supportedIn A _ e) (push_inclusion_mem_supportedIn A _ a), ?_⟩
  refine (show x = (x - n.sum (fun d m => m • modelDisc d) -
      push ℤ (Chains.inclusion A) (k + 1) e) + n.sum (fun d m => m • modelDisc d) +
      push ℤ (Chains.inclusion A) (k + 1) e by abel).trans ?_
  refine (congrArg (fun y => y + n.sum (fun d m => m • modelDisc d) +
    push ℤ (Chains.inclusion A) (k + 1) e) hw).trans ?_
  abel

theorem model_disc_independent (hk : 2 ≤ k) (hA : ∀ p, p ∈ A ↔ p.2 ≠ 0) (n : D →₀ ℤ)
    {w : Chains ℤ ((D × HandleSphere (k + 1)) × Ambient (k + 1)) (k + 1 + 1)}
    {u : Chains ℤ ((D × HandleSphere (k + 1)) × Ambient (k + 1)) (k + 1)}
    (hu : u ∈ supportedIn ℤ A (k + 1))
    (h : n.sum (fun d m => m • modelDisc d) = boundary ℤ (k + 1) w + u) : n = 0 := by
  classical
  obtain ⟨v, hv⟩ := exists_chain_of_mem_supportedIn A hu
  let c' : Chains ℤ A k := n.sum fun d m => m • push ℤ (modelMeridian hA d) k (sphereChain k)
  have hsum : boundary ℤ k (n.sum fun d m => m • modelDisc d) =
      push ℤ (Chains.inclusion A) k c' := by
    rw [map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun d _ => ?_
    rw [map_zsmul, map_zsmul, boundary_modelDisc (by omega) hA]
  have hc' : boundary ℤ k v = c' := by
    refine push_injective (Chains.inclusion A) Subtype.val_injective k ?_
    rw [push_boundary, hv, ← hsum, h, map_add]
    have e : boundary ℤ k (boundary ℤ (k + 1) w) = 0 := (singularComplex ℤ _).d_sq k w
    rw [e, zero_add]
  ext d
  let r : C(A, HandleSphere (k + 1)) :=
    (isRadial_punctured (k + 1)).normalize.comp
      ⟨fun q => ⟨q.1.2, (hA _).1 q.2⟩,
        (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  let ρ : C(D × HandleSphere (k + 1), HandleSphere (k + 1)) :=
    ⟨fun p => if p.1 = d then p.2 else basePoint k,
      continuous_prod_of_discrete_left.2 fun d' => by
        by_cases hd : d' = d
        · simp only [hd, ite_eq_left]
          exact continuous_id
        · simp only [hd, ite_eq_right, not_false_iff]
          exact continuous_const⟩
  let π₁ : C(A, D × HandleSphere (k + 1)) :=
    ⟨fun q => (q.1.1.1, r q), (continuous_fst.comp (continuous_fst.comp
      continuous_subtype_val)).prodMk r.continuous⟩
  have hr : ∀ (d' : D) (s : HandleSphere (k + 1)), r (modelMeridian hA d' s) = s := by
    intro d' s
    refine Subtype.ext ?_
    change ‖(s : Ambient (k + 1))‖⁻¹ • (s : Ambient (k + 1)) = s
    rw [mem_sphere_zero_iff_norm.1 s.2, inv_one, one_smul]
  have hsame : (ρ.comp π₁).comp (modelMeridian hA d) = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun s => ?_
    change (if d = d then r (modelMeridian hA d s) else basePoint k) = s
    rw [ite_eq_left rfl, hr]
  have hother : ∀ d', d' ≠ d →
      (ρ.comp π₁).comp (modelMeridian hA d') = ContinuousMap.const _ (basePoint k) := by
    intro d' hd
    refine ContinuousMap.ext fun s => ?_
    change (if d' = d then r (modelMeridian hA d' s) else basePoint k) = basePoint k
    rw [ite_eq_right hd]
  have h₀ : Homology.map ℤ (ρ.comp π₁) k (Homology.map ℤ (modelMeridian hA d) k
      (sphereClass k)) = sphereClass k := by
    rw [← LinearMap.comp_apply, ← Homology.map_comp, hsame, Homology.map_id, LinearMap.id_apply]
  have h₁ : ∀ d', d' ≠ d → Homology.map ℤ (ρ.comp π₁) k (Homology.map ℤ (modelMeridian hA d') k
      (sphereClass k)) = 0 := by
    intro d' hd
    have : Subsingleton (Homology ℤ PUnit.{1} k) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact subsingleton_of_contractible ℤ m
    rw [← LinearMap.comp_apply, ← Homology.map_comp, hother d' hd,
      show ContinuousMap.const (HandleSphere (k + 1)) (basePoint k) =
        (ContinuousMap.const PUnit.{1} (basePoint k)).comp
          (ContinuousMap.const (HandleSphere (k + 1)) PUnit.unit) from rfl,
      Homology.map_comp, LinearMap.comp_apply,
      Subsingleton.elim (Homology.map ℤ (ContinuousMap.const (HandleSphere (k + 1)) PUnit.unit) k
        (sphereClass k)) 0, map_zero]
  have hc'' : push ℤ (ρ.comp π₁) k c' = boundary ℤ k (push ℤ (ρ.comp π₁) (k + 1) v) := by
    rw [← hc', push_boundary]
  have h₂ : n d • sphereClass k = 0 := by
    have e : push ℤ (ρ.comp π₁) k c' = n.sum fun d' m => m • push ℤ (ρ.comp π₁) k
        (push ℤ (modelMeridian hA d') k (sphereChain k)) := by
      rw [map_finsuppSum]
      exact Finsupp.sum_congr fun d' _ => map_zsmul _ _ _
    have hcyc : ∀ d', push ℤ (ρ.comp π₁) k (push ℤ (modelMeridian hA d') k (sphereChain k)) ∈
        (singularComplex ℤ (HandleSphere (k + 1))).cycles k := fun d' =>
      (inducedMap ℤ (ρ.comp π₁)).maps_cycles
        ((inducedMap ℤ (modelMeridian hA d')).maps_cycles (sphereChain_spec k).1)
    have hclass : ∀ d', (singularComplex ℤ _).quotientMap k ⟨_, hcyc d'⟩ =
        Homology.map ℤ (ρ.comp π₁) k (Homology.map ℤ (modelMeridian hA d') k (sphereClass k)) := by
      intro d'
      rw [map_sphereClass_eq_cycleClass]
      exact (ChainMap.homologyMap_cycleClass (inducedMap ℤ (ρ.comp π₁)) _).symm
    have hzero : (singularComplex ℤ (HandleSphere (k + 1))).quotientMap k
        (n.sum fun d' m => m • ⟨_, hcyc d'⟩) = 0 := by
      have hmem : (n.sum fun d' m => m • (⟨_, hcyc d'⟩ :
          (singularComplex ℤ (HandleSphere (k + 1))).cycles k)).1 ∈
          (singularComplex ℤ (HandleSphere (k + 1))).boundaries k := by
        refine ⟨push ℤ (ρ.comp π₁) (k + 1) v, ?_⟩
        refine hc''.symm.trans (e.trans ?_)
        refine Eq.symm ?_
        refine (map_finsuppSum ((singularComplex ℤ (HandleSphere (k + 1))).cycles k).subtype n
          _).trans ?_
        exact Finsupp.sum_congr fun _ _ => rfl
      exact ((singularComplex ℤ (HandleSphere (k + 1))).cycleClass_eq_zero_iff
        (Subtype.property _)).2 hmem
    rw [map_finsuppSum] at hzero
    simp only [map_zsmul, hclass] at hzero
    rw [Finsupp.sum, Finset.sum_eq_single d] at hzero
    · rwa [h₀] at hzero
    · intro d' _ hd
      rw [h₁ d' hd, zsmul_zero]
    · intro hd
      rw [Finsupp.notMem_support_iff.1 hd, zero_zsmul]
  exact eq_zero_of_zsmul_sphereClass hk _ h₂

end Model

end Novikov.WallSurgery.Odd
