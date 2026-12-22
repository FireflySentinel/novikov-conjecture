module

public import Novikov.HomotopySphere.EvenSurgery.SphereMaps
public import Novikov.HomotopySphere.OddSurgery.Linking.Sphere
public import Novikov.PositiveDeterminantPath
public import Novikov.SmoothCobordism.Slide.Sphere
public import OAI.Topology.SingularHomology.Excision

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup OAI.Topology.HomotopyGroup.BasedSimplex
open scoped RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open OddSurgery (sphereReflect norm_sphereReflect contDiff_sphereReflect lastReflect
  exists_homology_sphere_equiv)

theorem push_congr_of_supportedIn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} {U : Set X} (h : EqOn f g U) {m : ℕ} {c : Chains ℤ X m}
    (hc : c ∈ supportedIn ℤ U m) : push ℤ f m c = push ℤ g m c := by
  refine supported_le (M := LinearMap.eqLocus (push ℤ f m) (push ℤ g m)) (fun t ht => ?_) hc
  change push ℤ f m (generator t) = push ℤ g m (generator t)
  rw [push_generator, push_generator]
  exact congrArg _ (ContinuousMap.ext fun s => h (ht s))

theorem homology_map_add_glue {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {U V : Set S} (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ) {a b e h : C(S, X)}
    (heU : EqOn e b U) (heV : EqOn e a V) (hhU : EqOn h a U) (hhV : EqOn h b V) (m : ℕ)
    (z : Homology ℤ S m) :
    Homology.map ℤ e m z + Homology.map ℤ h m z =
      Homology.map ℤ a m z + Homology.map ℤ b m z := by
  obtain ⟨c₀, hc₀, rfl⟩ := (singularComplex ℤ S).exists_representative m z
  obtain ⟨c, rfl⟩ : ∃ c : Chains ℤ S m, c = c₀ := ⟨c₀, rfl⟩
  have hcy : c ∈ (singularComplex ℤ S).cycles m := hc₀
  have hcU : c ∈ Excision.unionChains ℤ U V m := by
    refine (Finsupp.mem_supported ℤ c).2 fun t _ s => ?_
    rw [hc]
    exact mem_univ _
  obtain ⟨y, -, hy⟩ := Excision.exists_small_representative hU hV c hcU
    ((Excision.smallComplex ℤ U V).projection.maps_cycles hcy)
  set c' : Chains ℤ S m := c - Chains.boundary ℤ m y with hc'
  have hcy' : c' ∈ (singularComplex ℤ S).cycles m := by
    exact sub_mem hcy ((singularComplex ℤ S).d_mem_cycles m y)
  have hcl : (singularComplex ℤ S).cycleClass c hcy = (singularComplex ℤ S).cycleClass c' hcy' := by
    refine ((singularComplex ℤ S).cycleClass_eq_iff hcy hcy').2 ⟨y, ?_⟩
    change Chains.boundary ℤ m y = c - c'
    exact (sub_sub_cancel c _).symm
  rw [hcl]
  obtain ⟨c₁, h₁, c₂, h₂, hsum⟩ := Submodule.mem_sup.1
    (show c' ∈ supportedIn ℤ U m ⊔ supportedIn ℤ V m from hy)
  have key : push ℤ e m c' + push ℤ h m c' = push ℤ a m c' + push ℤ b m c' := by
    rw [← hsum, map_add, map_add, map_add, map_add, push_congr_of_supportedIn heU h₁,
      push_congr_of_supportedIn heV h₂, push_congr_of_supportedIn hhU h₁,
      push_congr_of_supportedIn hhV h₂]
    abel
  have hmap (f : C(S, X)) : Homology.map ℤ f m ((singularComplex ℤ S).cycleClass c' hcy') =
      (singularComplex ℤ X).cycleClass (push ℤ f m c')
        ((inducedMap ℤ f).maps_cycles hcy') :=
    (inducedMap ℤ f).homologyMap_cycleClass hcy'
  rw [hmap e, hmap h, hmap a, hmap b]
  exact congrArg ((singularComplex ℤ X).quotientMap m) (Subtype.ext key)

theorem homology_map_const_eq_zero {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (x : X) (m : ℕ) (z : Homology ℤ S (m + 1)) :
    Homology.map ℤ (ContinuousMap.const S x) (m + 1) z = 0 := by
  have : ContractibleSpace ({x} : Set X) :=
    (convex_singleton (0 : ℝ)).contractibleSpace (singleton_nonempty _) |> fun _ =>
      (Homeomorph.homeomorphOfUnique ({x} : Set X) ({(0 : ℝ)} : Set ℝ)).contractibleSpace
  have := subsingleton_of_contractible ℤ (X := ({x} : Set X)) m
  have e : ContinuousMap.const S x = (Chains.inclusion ({x} : Set X)).comp
      (ContinuousMap.const S ⟨x, rfl⟩) := rfl
  rw [e, Homology.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (Homology.map ℤ (ContinuousMap.const S (⟨x, rfl⟩ : ({x} : Set X))) (m + 1) z) 0,
    map_zero]

section Normalize

variable {d : ℕ}

def sphereOfNe {X : Type*} [TopologicalSpace X] (f : C(X, EuclideanSpace ℝ (Fin d)))
    (hf : ∀ x, f x ≠ 0) : C(X, HandleSphere d) :=
  ⟨fun x => ⟨‖f x‖⁻¹ • f x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hf x))⟩,
    Continuous.subtype_mk ((f.continuous.norm.inv₀ fun x => norm_ne_zero_iff.2 (hf x)).smul
      f.continuous) _⟩

def sphereNeg (d : ℕ) : C(HandleSphere d, HandleSphere d) :=
  ⟨fun s => -s, continuous_neg⟩

theorem homotopic_id_of_det_pos (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hL : 0 < LinearMap.det L) (f : C(HandleSphere d, HandleSphere d))
    (hf : ∀ s, (f s).1 = ‖L s.1‖⁻¹ • L s.1) : (ContinuousMap.id _).Homotopic f := by
  set e := (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv with he
  set A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' (e.toLinearMap ∘ₗ L ∘ₗ e.symm.toLinearMap)
    with hA
  have hdet : 0 < A.det := by
    rw [hA, LinearMap.det_toMatrix', LinearMap.det_conj]
    exact hL
  obtain ⟨γ, hγ⟩ := Novikov.joinedIn_one_of_det_pos A hdet
  let H : C(I × HandleSphere d, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun p => e.symm ((γ p.1).mulVec (e p.2.1)), by
      refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp ?_
      exact (γ.continuous.comp continuous_fst).matrix_mulVec
        ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp
          (continuous_subtype_val.comp continuous_snd))⟩
  have hH : ∀ p, H p ≠ 0 := fun p h => by
    have h0 : (γ p.1).mulVec (e p.2.1) = 0 := e.symm.injective (h.trans (map_zero e.symm).symm)
    have h1 := Matrix.eq_zero_of_mulVec_eq_zero (hγ p.1) h0
    have h2 : p.2.1 = 0 := e.injective (h1.trans (map_zero e).symm)
    exact ne_zero_of_mem_unit_sphere p.2 h2
  refine ⟨⟨sphereOfNe H hH, fun s => Subtype.ext ?_, fun s => Subtype.ext ?_⟩⟩
  · have h : H (0, s) = s.1 := by
      change e.symm ((γ 0).mulVec (e s.1)) = s.1
      rw [γ.source, Matrix.one_mulVec, e.symm_apply_apply]
    change ‖H (0, s)‖⁻¹ • H (0, s) = s.1
    rw [h, norm_eq_of_mem_sphere, inv_one, one_smul]
  · have h : H (1, s) = L s.1 := by
      change e.symm ((γ 1).mulVec (e s.1)) = L s.1
      rw [γ.target, hA, LinearMap.toMatrix'_mulVec]
      change e.symm (e (L (e.symm (e s.1)))) = L s.1
      rw [e.symm_apply_apply, e.symm_apply_apply]
    change ‖H (1, s)‖⁻¹ • H (1, s) = (f s).1
    rw [h, hf]

theorem homotopic_sphereNeg (hd : Even d) :
    (ContinuousMap.id (HandleSphere d)).Homotopic (sphereNeg d) := by
  refine homotopic_id_of_det_pos (-LinearMap.id) ?_ _ fun s => ?_
  · have h : (-LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = (-1 : ℝ) • LinearMap.id := by
      rw [neg_one_smul]
    rw [h, LinearMap.det_smul, finrank_euclideanSpace_fin, hd.neg_one_pow, LinearMap.det_id,
      mul_one]
    exact one_pos
  · change -s.1 = ‖-s.1‖⁻¹ • -s.1
    rw [norm_neg, norm_eq_of_mem_sphere, inv_one, one_smul]

theorem exists_rotation_homotopic (hd : 2 ≤ d) (a b : HandleSphere d) :
    ∃ ρ : C(HandleSphere d, HandleSphere d), (ContinuousMap.id _).Homotopic ρ ∧ ρ a = b := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨ContinuousMap.id _, ContinuousMap.Homotopic.refl _, rfl⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d - 1 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hb0 : b.1 ≠ 0 := ne_zero_of_mem_unit_sphere b
  obtain ⟨z, hz0, hzb⟩ : ∃ z : EuclideanSpace ℝ (Fin d), z ≠ 0 ∧ ⟪b.1, z⟫ = 0 := by
    have h : (ℝ ∙ b.1)ᗮ ≠ ⊥ := by
      intro h
      have h1 := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := d - 1) hb0
      rw [h, finrank_bot] at h1
      omega
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact ⟨z, hz0, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hz⟩
  set R₁ := (ℝ ∙ (a.1 - b.1))ᗮ.reflection with hR₁
  set R₂ := (ℝ ∙ z)ᗮ.reflection with hR₂
  have hab' : a.1 - b.1 ≠ 0 := sub_ne_zero.2 fun h => hab (Subtype.ext h)
  have h₁ : R₁ a.1 = b.1 := Submodule.reflection_sub (by
    rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere])
  have h₂ : R₂ b.1 = b.1 := by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by rw [real_inner_comm, hzb])
  have hdet (v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0) :
      LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv.toLinearMap) = -1 := by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv,
      pow_one]
  set L := R₂.toLinearEquiv.toLinearMap ∘ₗ R₁.toLinearEquiv.toLinearMap with hL
  have hLn (s : HandleSphere d) : ‖L s.1‖ = 1 := by
    change ‖R₂ (R₁ s.1)‖ = 1
    rw [R₂.norm_map, R₁.norm_map, norm_eq_of_mem_sphere]
  let ρ : C(HandleSphere d, HandleSphere d) :=
    ⟨fun s => ⟨L s.1, mem_sphere_zero_iff_norm.2 (hLn s)⟩,
      Continuous.subtype_mk (R₂.continuous.comp (R₁.continuous.comp continuous_subtype_val)) _⟩
  refine ⟨ρ, homotopic_id_of_det_pos L ?_ ρ fun s => ?_, Subtype.ext ?_⟩
  · rw [hL, LinearMap.det_comp, hR₁, hR₂, hdet z hz0, hdet _ hab']
    norm_num
  · change L s.1 = ‖L s.1‖⁻¹ • L s.1
    rw [hLn, inv_one, one_smul]
  · change R₂ (R₁ a.1) = b.1
    rw [h₁, h₂]

end Normalize

theorem homotopyClass_eq_of_basedClass_eq {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (y : Y) (j : ℕ) (hH : ∀ i, 0 < i → i < j + 2 → Subsingleton (Homology ℤ Y i))
    (f g : BasedSimplex y (j + 2)) (hfg : basedClass y (j + 1) f = basedClass y (j + 1) g) :
    f.homotopyClass = g.homotopyClass := by
  obtain ⟨b, hb⟩ := (Submodule.Quotient.eq _).1 hfg
  have hb' : Chains.boundary ℤ (j + 2) b = basedCycle y (j + 2) f - basedCycle y (j + 2) g := hb
  have hv : ∀ i ≤ j + 3, i < j + 2 → Hurewicz.Vanishes y i := fun i _ hi =>
    vanishes_of_homology_lt y (j + 2) hH i hi
  obtain ⟨t⟩ := Hurewicz.SimplexHomotopies.exists_of_vanishes (x := y) (p := fun i => i < j + 2)
    (n := j + 3) hv (fun i _ hi => by omega)
  let := (BasedSimplex.fillingRelation y (j + 2)).addCommGroup (by omega : 4 ≤ j + 2 + 2)
  have h2 : (j + 1) + 1 ≤ j + 3 := by omega
  have h1 : j + 1 < j + 2 := by omega
  let E (s : SingularSimplex Y (j + 2)) : BasedSimplex y (j + 2) :=
    Hurewicz.SimplexHomotopies.basedEndpoint t h2 h1 s
  let Z : Chains ℤ Y (j + 2) →ₗ[ℤ] BasedSimplex.HomotopyClasses y (j + 2) :=
    linearExtend fun s => (E s).homotopyClass
  have hZ : Z.comp (Chains.boundary ℤ (j + 2)) = 0 := by
    apply Chains.hom_ext
    intro s
    let F : Fin (j + 4) → BasedSimplex y (j + 2) := fun i => E (s.comp (facet i))
    have hF : HasFilling F := ⟨Hurewicz.SimplexHomotopies.endpoint t s, fun i =>
      ContinuousMap.ext fun x => t.on_facet (j + 2) le_rfl s 1 x i⟩
    have e := BasedSimplex.alternating_sum_eq_zero y (j + 2) (by omega) F hF
    rw [LinearMap.comp_apply, boundary_generator, map_sum, LinearMap.zero_apply]
    simp only [Z, map_smul, linearExtend_generator]
    exact e
  have h0 : Z (Chains.boundary ℤ (j + 2) b) = 0 := DFunLike.congr_fun hZ b
  rw [hb', basedCycle, basedCycle, map_sub, map_sub, map_sub] at h0
  simp only [Z, linearExtend_generator] at h0
  rw [sub_sub_sub_cancel_right, sub_eq_zero] at h0
  rw [Hurewicz.SimplexHomotopies.class_eq_basedEndpoint t h2 h1 f,
    Hurewicz.SimplexHomotopies.class_eq_basedEndpoint t h2 h1 g]
  exact h0

theorem simplyConnectedSpace_handleSphere (m : ℕ) : SimplyConnectedSpace (HandleSphere (m + 3)) :=
  have : PathConnectedSpace (HandleSphere (m + 3)) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < m + 3)) 0 zero_le_one)
  SmoothCobordism.Slide.simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)

theorem subsingleton_homology_handleSphere (m i : ℕ) (h0 : 0 < i) (hi : i < m + 2) :
    Subsingleton (Homology ℤ (HandleSphere (m + 3)) i) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact _root_.Novikov.HomotopySphere.subsingleton_homology_sphere (m + 1) j (by omega)

theorem homotopic_of_homology_map_eq (m : ℕ) (u v : C(HandleSphere (m + 3), HandleSphere (m + 3)))
    (h : ∀ x : Homology ℤ (HandleSphere (m + 3)) (m + 2),
      Homology.map ℤ u (m + 2) x = Homology.map ℤ v (m + 2) x) : u.Homotopic v := by
  have := simplyConnectedSpace_handleSphere m
  obtain ⟨q, p₀, hqb, hqs, hqi⟩ := exists_simplex_collapse (m + 1)
  obtain ⟨ρ, hρ, hρp⟩ := exists_rotation_homotopic (d := m + 3) (by omega) (v p₀) (u p₀)
  set v' := ρ.comp v with hv'
  have hvv' : v.Homotopic v' := by
    have := hρ.comp (ContinuousMap.Homotopic.refl v)
    rwa [ContinuousMap.id_comp] at this
  have hv'p : v' p₀ = u p₀ := hρp
  set y := u p₀ with hy
  let Q : BasedSimplex p₀ (m + 2) := ⟨q, hqb⟩
  let f : BasedSimplex y (m + 2) := ⟨u.comp q, fun s hs => congrArg u (hqb s hs)⟩
  let g : BasedSimplex y (m + 2) :=
    ⟨v'.comp q, fun s hs => (congrArg v' (hqb s hs)).trans hv'p⟩
  have hpush (w : C(HandleSphere (m + 3), HandleSphere (m + 3))) (hw : w p₀ = y)
      (W : BasedSimplex y (m + 2)) (hW : W.simplex = w.comp q) :
      Homology.map ℤ w (m + 2) (basedClass p₀ (m + 1) Q) = basedClass y (m + 1) W := by
    have hmap : push ℤ w (m + 2) (basedCycle p₀ (m + 2) Q) = basedCycle y (m + 2) W := by
      rw [basedCycle, basedCycle, map_sub, push_generator, push_generator, hW]
      refine congrArg _ (congrArg generator (ContinuousMap.ext fun _ => hw))
    refine ((inducedMap ℤ w).homologyMap_cycleClass (basedCycle_mem p₀ (m + 1) Q)).trans ?_
    exact congrArg ((singularComplex ℤ (HandleSphere (m + 3))).quotientMap (m + 2))
      (Subtype.ext hmap)
  have hc : basedClass y (m + 1) f = basedClass y (m + 1) g := by
    rw [← hpush u rfl f rfl, ← hpush v' hv'p g rfl, h, hv',
      Homology.map_eq_of_homotopic ℤ (show (ρ.comp v).Homotopic v from hvv'.symm)]
  have hcl := homotopyClass_eq_of_basedClass_eq y m
    (subsingleton_homology_handleSphere m) f g hc
  obtain ⟨H⟩ := BasedSimplex.homotopyClass_eq_iff.1 hcl
  set Φ : C(I × Simplex (m + 2), I × HandleSphere (m + 3)) :=
    (ContinuousMap.id _).prodMap q with hΦ
  have hΦs : Surjective Φ := surjective_id.prodMap hqs
  have hΦq : IsQuotientMap Φ := Φ.continuous.isClosedMap.isQuotientMap Φ.continuous hΦs
  have hfac : FactorsThrough H.toContinuousMap Φ := by
    rintro ⟨s, a⟩ ⟨s', b⟩ hab
    obtain ⟨rfl, hab⟩ := Prod.ext_iff.1 hab
    rcases hqi a b hab with rfl | ⟨ha, hb⟩
    · rfl
    · change H (s, a) = H (s, b)
      rw [H.eq_fst s ha, H.eq_fst s hb, f.boundary_eq a ha, f.boundary_eq b hb]
  set G : C(I × HandleSphere (m + 3), HandleSphere (m + 3)) :=
    hΦq.lift H.toContinuousMap hfac with hGd
  have hG : ∀ s a, G (s, q a) = H (s, a) := fun s a =>
    DFunLike.congr_fun (hΦq.lift_comp H.toContinuousMap hfac) (s, a)
  have huv : u.Homotopic v' := by
    refine ⟨⟨G, fun x => ?_, fun x => ?_⟩⟩
    · obtain ⟨a, rfl⟩ := hqs x
      exact (hG 0 a).trans (H.apply_zero a)
    · obtain ⟨a, rfl⟩ := hqs x
      exact (hG 1 a).trans (H.apply_one a)
  exact huv.trans hvv'.symm

theorem exists_sphere_generator (m : ℕ) :
    ∃ e : Homology ℤ (HandleSphere (m + 3)) (m + 2) ≃ₗ[ℤ] ℤ,
      ∀ x, x = e x • e.symm 1 := by
  obtain ⟨⟨e⟩, -⟩ := exists_homology_sphere_equiv m
  refine ⟨e, fun x => e.injective ?_⟩
  rw [map_zsmul, e.apply_symm_apply, smul_eq_mul, mul_one]

theorem homology_map_eq_smul (m : ℕ) (u : C(HandleSphere (m + 3), HandleSphere (m + 3))) :
    ∃ d : ℤ, ∀ x : Homology ℤ (HandleSphere (m + 3)) (m + 2),
      Homology.map ℤ u (m + 2) x = d • x := by
  obtain ⟨e, he⟩ := exists_sphere_generator m
  refine ⟨e (Homology.map ℤ u (m + 2) (e.symm 1)), fun x => ?_⟩
  conv_lhs => rw [he x]
  conv_rhs => rw [he x]
  rw [map_zsmul, smul_comm]
  congr 1
  exact he _

theorem exists_map_of_degree (m : ℕ) (d : ℤ) :
    ∃ w : C(HandleSphere (m + 3), HandleSphere (m + 3)),
      ∀ x : Homology ℤ (HandleSphere (m + 3)) (m + 2), Homology.map ℤ w (m + 2) x = d • x := by
  obtain ⟨e, he⟩ := exists_sphere_generator m
  set a := e.symm 1 with ha
  have := simplyConnectedSpace_handleSphere m
  obtain ⟨g, c, hc, hg⟩ := exists_sphere_map (m + 1) (by omega) (X := HandleSphere (m + 3))
    (subsingleton_homology_handleSphere m) (d • a)
  have hec : IsUnit (e c) := by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
      (show a ∈ AddSubgroup.zmultiples c from hc ▸ AddSubgroup.mem_top _)
    have h := congrArg e hn
    rw [map_zsmul, ha, e.apply_symm_apply, smul_eq_mul] at h
    exact isUnit_iff_exists_inv.2 ⟨n, by rw [mul_comm]; exact h⟩
  obtain ⟨w, hw⟩ : ∃ w : C(HandleSphere (m + 3), HandleSphere (m + 3)),
      Homology.map ℤ w (m + 2) a = d • a := by
    rcases Int.isUnit_iff.1 hec with h | h
    · have hca : c = a := by rw [he c, h, one_smul]
      exact ⟨g, hca ▸ hg⟩
    · have hca : c = -a := by rw [he c, h, neg_one_smul]
      refine ⟨g.comp (lastReflect m), ?_⟩
      rw [Homology.map_comp, LinearMap.comp_apply]
      have hr : Homology.map ℤ (lastReflect m) (m + 2) a = -a :=
        (exists_homology_sphere_equiv m).2 a
      rw [hr, ← hca, hg]
  refine ⟨w, fun x => ?_⟩
  conv_lhs => rw [he x]
  conv_rhs => rw [he x]
  rw [map_zsmul, hw, smul_comm]

def poleAxis (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1

theorem norm_poleAxis (d : ℕ) : ‖poleAxis d‖ = 1 := by
  rw [poleAxis, PiLp.norm_single, norm_one]

theorem norm_sphereReflect_poleAxis (d : ℕ) (s : HandleSphere (d + 1)) :
    ‖sphereReflect s.1 (poleAxis d)‖ = 1 := by
  rw [norm_sphereReflect (norm_eq_of_mem_sphere s), norm_poleAxis]

def reflectMap (d : ℕ) : C(HandleSphere (d + 1), HandleSphere (d + 1)) :=
  ⟨fun s => ⟨sphereReflect s.1 (poleAxis d),
      mem_sphere_zero_iff_norm.2 (norm_sphereReflect_poleAxis d s)⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (contDiff_sphereReflect.continuous.comp continuous_subtype_val).clm_apply
      continuous_const⟩

theorem reflectMap_apply (d : ℕ) (s : HandleSphere (d + 1)) :
    (reflectMap d s).1 = poleAxis d - (2 * s.1 0) • s.1 := by
  change poleAxis d - (2 : ℝ) • (innerSL ℝ s.1 (poleAxis d)) • s.1 = _
  rw [innerSL_apply_apply, poleAxis, EuclideanSpace.inner_single_right, one_mul, smul_smul]
  simp

theorem reflectMap_neg (d : ℕ) (s : HandleSphere (d + 1)) :
    reflectMap d (-s) = reflectMap d s := by
  refine Subtype.ext ?_
  rw [reflectMap_apply, reflectMap_apply]
  change _ - (2 * -s.1 0) • -s.1 = _
  rw [mul_neg, neg_smul, smul_neg, neg_neg]

def clampHalf (t : ℝ) : ℝ := max (-(1 / 2)) (min (1 / 2) t)

theorem continuous_clampHalf : Continuous clampHalf :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampHalf_neg (t : ℝ) : clampHalf (-t) = -clampHalf t := by
  unfold clampHalf
  rcases le_total t (-(1 / 2)) with h | h <;> rcases le_total t (1 / 2) with h' | h' <;>
    simp only [max_def, min_def] <;> split_ifs <;> linarith

theorem clampHalf_of_abs_le {t : ℝ} (h : |t| ≤ 1 / 2) : clampHalf t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [clampHalf, min_eq_right h2, max_eq_right h1]

def bandCollapseVector (d : ℕ) (c : ℝ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  v - (c * clampHalf (v 0)) • poleAxis d

theorem bandCollapseVector_zero (d : ℕ) (c : ℝ) (v : EuclideanSpace ℝ (Fin (d + 1))) :
    bandCollapseVector d c v 0 = v 0 - c * clampHalf (v 0) := by
  simp [bandCollapseVector, poleAxis]

theorem bandCollapseVector_ne_zero (d : ℕ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (s : HandleSphere (d + 1)) : bandCollapseVector d c s.1 ≠ 0 := by
  intro h
  have h0 : s.1 0 - c * clampHalf (s.1 0) = 0 := by
    rw [← bandCollapseVector_zero d, h]
    rfl
  have hs : s.1 = (c * clampHalf (s.1 0)) • poleAxis d := sub_eq_zero.1 h
  have hn : |c * clampHalf (s.1 0)| = 1 := by
    have h1 := congrArg norm hs
    rwa [norm_eq_of_mem_sphere, norm_smul, norm_poleAxis, mul_one, Real.norm_eq_abs,
      eq_comm] at h1
  have h2 : |clampHalf (s.1 0)| ≤ 1 / 2 := abs_le.2
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rw [abs_mul, abs_of_nonneg hc.1] at hn
  have := mul_le_mul hc.2 h2 (abs_nonneg _) zero_le_one
  linarith

def bandCollapseHomotopy (d : ℕ) : C(I × HandleSphere (d + 1), HandleSphere (d + 1)) :=
  sphereOfNe ⟨fun p => bandCollapseVector d p.1 p.2.1, by
    unfold bandCollapseVector
    refine (continuous_subtype_val.comp continuous_snd).sub ?_
    refine ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_clampHalf.comp ?_)).smul continuous_const
    exact (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)⟩
    fun p => bandCollapseVector_ne_zero d p.1.2 p.2

def bandCollapse (d : ℕ) : C(HandleSphere (d + 1), HandleSphere (d + 1)) :=
  (bandCollapseHomotopy d).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))

theorem homotopic_bandCollapse (d : ℕ) :
    (ContinuousMap.id (HandleSphere (d + 1))).Homotopic (bandCollapse d) := by
  refine ⟨⟨bandCollapseHomotopy d, fun s => Subtype.ext ?_, fun _ => rfl⟩⟩
  change ‖bandCollapseVector d 0 s.1‖⁻¹ • bandCollapseVector d 0 s.1 = s.1
  rw [show bandCollapseVector d 0 s.1 = s.1 by simp [bandCollapseVector], norm_eq_of_mem_sphere,
    inv_one, one_smul]

theorem bandCollapse_apply (d : ℕ) (s : HandleSphere (d + 1)) :
    (bandCollapse d s).1 = ‖bandCollapseVector d 1 s.1‖⁻¹ • bandCollapseVector d 1 s.1 := rfl

theorem bandCollapse_zero_apply (d : ℕ) (s : HandleSphere (d + 1)) :
    (bandCollapse d s).1 0 =
      ‖bandCollapseVector d 1 s.1‖⁻¹ * (s.1 0 - clampHalf (s.1 0)) := by
  rw [bandCollapse_apply]
  change ‖bandCollapseVector d 1 s.1‖⁻¹ * bandCollapseVector d 1 s.1 0 = _
  rw [bandCollapseVector_zero, one_mul]

theorem bandCollapse_neg (d : ℕ) (s : HandleSphere (d + 1)) :
    bandCollapse d (-s) = -bandCollapse d s := by
  have h : bandCollapseVector d 1 (-s.1) = -bandCollapseVector d 1 s.1 := by
    unfold bandCollapseVector
    rw [show (-s.1) 0 = -(s.1 0) from rfl, clampHalf_neg, mul_neg, neg_smul]
    abel
  refine Subtype.ext ?_
  change ‖bandCollapseVector d 1 (-s.1)‖⁻¹ • bandCollapseVector d 1 (-s.1) =
    -(‖bandCollapseVector d 1 s.1‖⁻¹ • bandCollapseVector d 1 s.1)
  rw [h, norm_neg, smul_neg]

theorem reflectMap_bandCollapse_of_abs_le (d : ℕ) (s : HandleSphere (d + 1))
    (h : |s.1 0| ≤ 1 / 2) : (reflectMap d (bandCollapse d s)).1 = poleAxis d := by
  rw [reflectMap_apply, bandCollapse_zero_apply, clampHalf_of_abs_le h, sub_self, mul_zero,
    mul_zero, zero_smul, sub_zero]

theorem homology_map_reflectMap (m : ℕ) (hm : Even (m + 3))
    (x : Homology ℤ (HandleSphere (m + 3)) (m + 2)) :
    Homology.map ℤ (reflectMap (m + 2)) (m + 2) x = (2 : ℤ) • x := by
  let S := HandleSphere (m + 3)
  set r : C(S, S) := (reflectMap (m + 2)).comp (bandCollapse (m + 2)) with hr
  let e₀ : S := ⟨poleAxis (m + 2), mem_sphere_zero_iff_norm.2 (norm_poleAxis _)⟩
  have h0c : Continuous fun s : S => s.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  have hband (s : S) (h : |s.1 0| ≤ 1 / 2) : r s = e₀ :=
    Subtype.ext (reflectMap_bandCollapse_of_abs_le (m + 2) s h)
  let a : C(S, S) := ⟨fun s => if 0 ≤ s.1 0 then r s else e₀,
    Continuous.if_le r.continuous continuous_const continuous_const h0c fun s hs =>
      hband s (by rw [← hs, abs_zero]; norm_num)⟩
  let b : C(S, S) := ⟨fun s => if s.1 0 ≤ 0 then r s else e₀,
    Continuous.if_le r.continuous continuous_const h0c continuous_const fun s hs =>
      hband s (by rw [hs, abs_zero]; norm_num)⟩
  have hglue := homology_map_add_glue (U := {s : S | -(1 / 4) < s.1 0})
    (V := {s : S | s.1 0 < 1 / 4}) (isOpen_lt continuous_const h0c)
    (isOpen_lt h0c continuous_const)
    (eq_univ_of_forall fun s => by
      rcases lt_or_ge (-(1 / 4)) (s.1 0) with h | h
      · exact Or.inl h
      · exact Or.inr (show s.1 0 < 1 / 4 by linarith))
    (a := b) (b := a) (e := r) (h := ContinuousMap.const S e₀)
    (fun s (hs : -(1 / 4) < s.1 0) => by
      change r s = if 0 ≤ s.1 0 then r s else e₀
      split_ifs with h
      · rfl
      · exact hband s (abs_le.2 ⟨by linarith, by linarith [not_le.1 h]⟩))
    (fun s (hs : s.1 0 < 1 / 4) => by
      change r s = if s.1 0 ≤ 0 then r s else e₀
      split_ifs with h
      · rfl
      · exact hband s (abs_le.2 ⟨by linarith [not_le.1 h], by linarith⟩))
    (fun s (hs : -(1 / 4) < s.1 0) => by
      change e₀ = if s.1 0 ≤ 0 then r s else e₀
      split_ifs with h
      · exact (hband s (abs_le.2 ⟨by linarith, by linarith⟩)).symm
      · rfl)
    (fun s (hs : s.1 0 < 1 / 4) => by
      change e₀ = if 0 ≤ s.1 0 then r s else e₀
      split_ifs with h
      · exact (hband s (abs_le.2 ⟨by linarith, by linarith⟩)).symm
      · rfl)
    (m + 2) x
  have hanti := homotopic_sphereNeg (d := m + 3) hm
  have hab : b = a.comp (sphereNeg (m + 3)) := by
    have hrn (s : S) : r (-s) = r s := by
      change reflectMap (m + 2) (bandCollapse (m + 2) (-s)) = _
      rw [bandCollapse_neg, reflectMap_neg]
      rfl
    refine ContinuousMap.ext fun s => ?_
    change (if s.1 0 ≤ 0 then r s else e₀) = if 0 ≤ -(s.1 0) then r (-s) else e₀
    simp only [neg_nonneg, hrn]
  have hne (s : S) : (a s).1 ≠ s.1 := by
    intro h
    by_cases hs : 0 ≤ s.1 0
    · have ha : a s = r s := ite_eq_left hs
      rw [ha] at h
      set w := bandCollapse (m + 2) s with hw
      have hw0 : 0 ≤ w.1 0 := by
        rw [hw, bandCollapse_zero_apply]
        refine mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (sub_nonneg.2 ?_)
        exact max_le (by linarith) (min_le_right _ _)
      have h' : poleAxis (m + 2) = s.1 + (2 * w.1 0) • w.1 := by
        rw [← h]
        change _ = (reflectMap (m + 2) w).1 + _
        rw [reflectMap_apply, sub_add_cancel]
      set N := ‖bandCollapseVector (m + 2) 1 s.1‖⁻¹ with hN
      have hN0 : 0 ≤ N := inv_nonneg.2 (norm_nonneg _)
      have hs' : s.1 = poleAxis (m + 2) := by
        have hi (i : Fin (m + 3)) (hi : i ≠ 0) : s.1 i = 0 := by
          have hwi : w.1 i = N * s.1 i := by
            change N * (s.1 i - (1 * clampHalf (s.1 0)) * poleAxis (m + 2) i) = _
            rw [poleAxis, PiLp.single_apply, ite_eq_right hi, mul_zero, sub_zero]
          have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin (m + 3)) => z i) h'
          have h2 : poleAxis (m + 2) i = 0 := by
            rw [poleAxis, PiLp.single_apply, ite_eq_right hi]
          change poleAxis (m + 2) i = s.1 i + (2 * w.1 0) * w.1 i at h1
          rw [h2, hwi] at h1
          have h3 : (1 + 2 * w.1 0 * N) * s.1 i = 0 := by linear_combination -h1
          exact (mul_eq_zero.1 h3).resolve_left (by positivity)
        have hsz : s.1 = s.1 0 • poleAxis (m + 2) := by
          ext i
          by_cases h0 : i = 0
          · subst h0
            simp [poleAxis]
          · rw [hi i h0]
            simp [poleAxis, h0]
        have h1 : |s.1 0| = 1 := by
          have := congrArg norm hsz
          rwa [norm_eq_of_mem_sphere, norm_smul, norm_poleAxis, mul_one, Real.norm_eq_abs,
            eq_comm] at this
        rw [abs_of_nonneg hs] at h1
        rw [hsz, h1, one_smul]
      have h1 : (reflectMap (m + 2) w).1 = poleAxis (m + 2) := h.trans hs'
      rw [reflectMap_apply, sub_eq_self, smul_eq_zero] at h1
      have h2 : w.1 0 = 0 := by
        rcases h1 with h1 | h1
        · linarith
        · exact absurd h1 (ne_zero_of_mem_unit_sphere w)
      rw [hw, bandCollapse_zero_apply, hs', show poleAxis (m + 2) 0 = 1 by simp [poleAxis]] at h2
      have h3 : clampHalf 1 = 1 / 2 := by
        rw [clampHalf, min_eq_left (by norm_num), max_eq_right (by norm_num)]
      rw [h3] at h2
      have h4 : bandCollapseVector (m + 2) 1 (poleAxis (m + 2)) ≠ 0 :=
        bandCollapseVector_ne_zero (m + 2) ⟨zero_le_one, le_rfl⟩ e₀
      rcases mul_eq_zero.1 h2 with h5 | h5
      · exact h4 (norm_eq_zero.1 (inv_eq_zero.1 h5))
      · norm_num at h5
    · have ha : a s = e₀ := ite_eq_right hs
      rw [ha] at h
      refine hs ?_
      rw [← h]
      change 0 ≤ poleAxis (m + 2) 0
      simp [poleAxis]
  have haid : (ContinuousMap.id S).Homotopic ((sphereNeg (m + 3)).comp a) := by
    let H : C(I × S, EuclideanSpace ℝ (Fin (m + 3))) :=
      ⟨fun p => (1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • -(a p.2).1, by
        refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul ?_)
        exact (continuous_subtype_val.comp (a.continuous.comp continuous_snd)).neg⟩
    have hH (p : I × S) : H p ≠ 0 := by
      intro h
      have h1 : (1 - (p.1 : ℝ)) • p.2.1 = (p.1 : ℝ) • (a p.2).1 := by
        rw [← sub_eq_zero, sub_eq_add_neg, ← smul_neg]
        exact h
      have h2 := congrArg norm h1
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
        Real.norm_of_nonneg (by linarith [p.1.2.2]), Real.norm_of_nonneg p.1.2.1] at h2
      rw [h2] at h1
      have h3 : (p.1 : ℝ) ≠ 0 := by
        intro h0
        rw [h0] at h2
        norm_num at h2
      exact hne p.2 (smul_right_injective _ h3 h1).symm
    refine ⟨⟨sphereOfNe H hH, fun s => Subtype.ext ?_, fun s => Subtype.ext ?_⟩⟩
    · have h : H (0, s) = s.1 := by
        change (1 - (0 : ℝ)) • s.1 + (0 : ℝ) • -(a s).1 = s.1
        rw [sub_zero, one_smul, zero_smul, add_zero]
      change ‖H (0, s)‖⁻¹ • H (0, s) = s.1
      rw [h, norm_eq_of_mem_sphere, inv_one, one_smul]
    · have h : H (1, s) = -(a s).1 := by
        change (1 - (1 : ℝ)) • s.1 + (1 : ℝ) • -(a s).1 = -(a s).1
        rw [sub_self, zero_smul, zero_add, one_smul]
      change ‖H (1, s)‖⁻¹ • H (1, s) = -(a s).1
      rw [h, norm_neg, norm_eq_of_mem_sphere, inv_one, one_smul]
  have haid' : (ContinuousMap.id S).Homotopic a := by
    have h := (ContinuousMap.Homotopic.refl (sphereNeg (m + 3))).comp haid
    rw [ContinuousMap.comp_id, ← ContinuousMap.comp_assoc,
      show (sphereNeg (m + 3)).comp (sphereNeg (m + 3)) = ContinuousMap.id _ from
        ContinuousMap.ext fun s => neg_neg s, ContinuousMap.id_comp] at h
    exact hanti.trans h
  have ha : Homology.map ℤ a (m + 2) x = x := by
    rw [← Homology.map_eq_of_homotopic ℤ haid', Homology.map_id, LinearMap.id_apply]
  have hb : Homology.map ℤ b (m + 2) x = x := by
    rw [hab, Homology.map_comp, LinearMap.comp_apply, ← Homology.map_eq_of_homotopic ℤ hanti,
      Homology.map_id, LinearMap.id_apply, ha]
  have hrr : Homology.map ℤ r (m + 2) x = Homology.map ℤ (reflectMap (m + 2)) (m + 2) x := by
    rw [hr, Homology.map_comp, LinearMap.comp_apply,
      ← Homology.map_eq_of_homotopic ℤ (homotopic_bandCollapse (m + 2)), Homology.map_id,
      LinearMap.id_apply]
  rw [homology_map_const_eq_zero e₀ (m + 1), add_zero, ha, hb, hrr] at hglue
  rw [hglue, two_smul]

end Novikov.HomotopySphere.EvenSurgery
