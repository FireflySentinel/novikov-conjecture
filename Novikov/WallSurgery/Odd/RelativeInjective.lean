module

public import Novikov.WallSurgery.Even.Kernel51
public import Novikov.WallSurgery.Odd.Defs
public import Novikov.WallSurgery.Odd.RelativeHurewicz
public import Mathlib.Topology.Instances.Shrink

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.HomotopyGroup
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality Novikov.Serre Novikov.Fibering.Whitehead
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass IsPoincarePair IsCapDuality
  isCapDuality_of_isFundamentalChain homologyMap_cap_relative cocyclePullback
  cohomologyPullback injective_and_surjective_of_section)

universe u v

section Cone

theorem exists_cone {Λ X : Type*} [TopologicalSpace Λ] [TopologicalSpace X] [CompactSpace Λ]
    {m : ℕ} (Γ : C(Λ × I × HandleSphere (m + 1), X))
    (h : ∀ l z z', Γ (l, 1, z) = Γ (l, 1, z')) [T2Space Λ] :
    ∃ B : C(Λ × closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, X),
      ∀ (l : Λ) (t : I) (z : HandleSphere (m + 1))
        (hb : (1 - (t : ℝ)) • z.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
        B (l, ⟨(1 - (t : ℝ)) • z.1, hb⟩) = Γ (l, t, z) := by
  have hB : ∀ q : Λ × I × HandleSphere (m + 1), (1 - (q.2.1 : ℝ)) • q.2.2.1 ∈
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 q.2.2.2, mul_one,
      Real.norm_of_nonneg (by linarith [q.2.1.2.2])]
    linarith [q.2.1.2.1]
  let r : C(Λ × I × HandleSphere (m + 1),
      Λ × closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    ⟨fun q => (q.1, ⟨(1 - (q.2.1 : ℝ)) • q.2.2.1, hB q⟩),
      continuous_fst.prodMk (((continuous_const.sub (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd))).smul (continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd))).subtype_mk _)⟩
  have : CompactSpace (HandleSphere (m + 1)) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have rs : Surjective r := by
    rintro ⟨l, y, hy⟩
    have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
    by_cases h0 : y = 0
    · refine ⟨(l, 1, basePoint m), Prod.ext rfl (Subtype.ext ?_)⟩
      change (1 - ((1 : I) : ℝ)) • (basePoint m).1 = y
      rw [Set.Icc.coe_one, sub_self, zero_smul, h0]
    · have hn : 0 < ‖y‖ := norm_pos_iff.2 h0
      refine ⟨(l, ⟨1 - ‖y‖, by linarith, by linarith⟩, ⟨‖y‖⁻¹ • y, ?_⟩),
        Prod.ext rfl (Subtype.ext ?_)⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      · change (1 - (1 - ‖y‖)) • ‖y‖⁻¹ • y = y
        rw [sub_sub_cancel, smul_inv_smul₀ hn.ne']
  have hr : IsQuotientMap r := r.continuous.isClosedMap.isQuotientMap r.continuous rs
  have hfac : FactorsThrough Γ r := by
    rintro ⟨l, t, z⟩ ⟨l', t', z'⟩ e
    have el : l = l' := (Prod.ext_iff.1 e).1
    have e' : (1 - (t : ℝ)) • z.1 = (1 - (t' : ℝ)) • z'.1 :=
      congrArg Subtype.val (Prod.ext_iff.1 e).2
    subst el
    have hn := congrArg norm e'
    rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 z.2, mem_sphere_zero_iff_norm.1 z'.2,
      mul_one, mul_one, Real.norm_of_nonneg (by linarith [t.2.2]),
      Real.norm_of_nonneg (by linarith [t'.2.2])] at hn
    have ht : t = t' := Subtype.ext (by linarith)
    subst ht
    by_cases h1t : (t : ℝ) = 1
    · have : t = 1 := Subtype.ext h1t
      rw [this]
      exact h l z z'
    · have hz : z = z' := Subtype.ext
        ((smul_right_inj (sub_ne_zero.2 (Ne.symm h1t))).1 e')
      rw [hz]
  refine ⟨hr.lift Γ hfac, fun l t z hb => ?_⟩
  exact DFunLike.congr_fun (hr.lift_comp Γ hfac) (l, t, z)

end Cone

section Sphere

theorem homotopic_of_sphereImage_eq_zero_level (j : ℕ) (hj : 1 ≤ j) {Y : Type}
    [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (hH : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology ℤ Y i))
    (G₁ G₂ : C(HandleSphere (j + 1 + 1), Y))
    (h : (sphereImage G₁ : Homology ℤ Y (j + 1)) = sphereImage G₂) : G₁.Homotopic G₂ := by
  obtain ⟨q, p₀, hqb, hqs, hqi⟩ := Novikov.HomotopySphere.EvenSurgery.exists_simplex_collapse j
  have hq : IsQuotientMap q :=
    (q.continuous.isClosedMap).isQuotientMap q.continuous hqs
  set y := G₁ p₀ with hy
  obtain ⟨G, hG, hGp⟩ : ∃ G : C(HandleSphere (j + 1 + 1), Y), G₂.Homotopic G ∧ G p₀ = y := by
    let γ : Path (G₂ p₀) y := (PathConnectedSpace.joined _ _).somePath
    have hv : vertex (0 : Fin (j + 1 + 1)) ∈ SimplexBoundary.boundary (j + 1) :=
      ⟨1, by
        change (vertex (0 : Fin (j + 1 + 1))).1 1 = 0
        exact Pi.single_eq_of_ne (show (1 : Fin (j + 1 + 1)) ≠ 0 from one_ne_zero) (1 : ℝ)⟩
    obtain ⟨H, H0, Hb, -⟩ := Hurewicz.extend_boundary_homotopy (x := y) (p := fun _ => False)
      (n := j + 1) (G₂.comp q) (γ.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩)
      (fun s => by
        change G₂ (q s.1) = γ 0
        rw [γ.source, hqb _ s.2]) (fun h => h.elim) (fun h => h.elim)
    have hfac : FactorsThrough (fun a : I × Simplex (j + 1) => H a) (Prod.map id q) := by
      rintro ⟨t, a⟩ ⟨t', b⟩ e
      have et : t = t' := (Prod.ext_iff.1 e).1
      have eq : q a = q b := (Prod.ext_iff.1 e).2
      subst et
      rcases hqi a b eq with hab | ⟨ha, hb⟩
      · rw [hab]
      · exact (Hb t ⟨a, ha⟩).trans (Hb t ⟨b, hb⟩).symm
    have hq' : IsQuotientMap ((ContinuousMap.id I).prodMap q) :=
      (continuous_id.prodMap q.continuous).isClosedMap.isQuotientMap
        (continuous_id.prodMap q.continuous) (surjective_id.prodMap hqs)
    let K : C(I × HandleSphere (j + 1 + 1), Y) := hq'.lift H hfac
    have hK : ∀ t a, K (t, q a) = H (t, a) := fun t a =>
      DFunLike.congr_fun (hq'.lift_comp H hfac) (t, a)
    refine ⟨⟨fun z => K (1, z), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      ⟨⟨K, fun z => ?_, fun _ => rfl⟩⟩, ?_⟩
    · obtain ⟨a, rfl⟩ := hqs z
      change K (0, q a) = G₂ (q a)
      rw [hK, H0]
      rfl
    · change K (1, p₀) = y
      rw [← hqb _ hv, hK]
      exact (Hb 1 ⟨_, hv⟩).trans γ.target
  have based : ∀ F : C(HandleSphere (j + 1 + 1), Y), F p₀ = y →
      ∀ s ∈ SimplexBoundary.boundary (j + 1), (F.comp q) s = y := fun F hF s hs => by
    change F (q s) = y
    rw [hqb s hs, hF]
  let f₁ : BasedSimplex y (j + 1) := ⟨G₁.comp q, based G₁ hy.symm⟩
  let f₂ : BasedSimplex y (j + 1) := ⟨G.comp q, based G hGp⟩
  let Q : BasedSimplex p₀ (j + 1) := ⟨q, hqb⟩
  have push_class : ∀ F : C(HandleSphere (j + 1 + 1), Y), ∀ hF : F p₀ = y,
      Homology.map ℤ F (j + 1) (Novikov.HomotopySphere.EvenSurgery.basedClass p₀ j Q) =
        Novikov.HomotopySphere.EvenSurgery.basedClass y j ⟨F.comp q, based F hF⟩ := by
    intro F hF
    have hmap : push ℤ F (j + 1) (Novikov.HomotopySphere.EvenSurgery.basedCycle p₀ (j + 1) Q) =
        Novikov.HomotopySphere.EvenSurgery.basedCycle y (j + 1) ⟨F.comp q, based F hF⟩ := by
      rw [Novikov.HomotopySphere.EvenSurgery.basedCycle,
        Novikov.HomotopySphere.EvenSurgery.basedCycle, map_sub, push_generator, push_generator]
      congr 2
      exact ContinuousMap.ext fun _ => hF
    refine ((inducedMap ℤ F).homologyMap_cycleClass
      (Novikov.HomotopySphere.EvenSurgery.basedCycle_mem p₀ j Q)).trans ?_
    exact congrArg ((singularComplex ℤ Y).quotientMap (j + 1)) (Subtype.ext hmap)
  have eq : Novikov.HomotopySphere.EvenSurgery.basedClass y j f₁ =
      Novikov.HomotopySphere.EvenSurgery.basedClass y j f₂ := by
    obtain ⟨g, hg⟩ := (Novikov.HomotopySphere.OddSurgery.isAddCyclic_homology_sphere (j + 1)
      (by omega)).exists_generator
    have gen : ∀ w : Homology ℤ (HandleSphere (j + 1 + 1)) (j + 1),
        ∃ n : ℤ, w = n • sphereClass (j + 1) := by
      refine Classical.epsilon_spec (p := fun z : Homology ℤ (HandleSphere (j + 1 + 1)) (j + 1) =>
        ∀ w, ∃ n : ℤ, w = n • z) ⟨g, fun w => ?_⟩
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg w)
      exact ⟨n, hn.symm⟩
    obtain ⟨a, ha⟩ := gen (Novikov.HomotopySphere.EvenSurgery.basedClass p₀ j Q)
    refine (push_class G₁ hy.symm).symm.trans (Eq.trans ?_ (push_class G hGp))
    rw [ha, map_zsmul, map_zsmul, ← Homology.map_eq_of_homotopic ℤ hG]
    exact congrArg (a • ·) h
  have hv := Novikov.HomotopySphere.EvenSurgery.vanishes_of_homology_lt y (j + 1) hH
  obtain ⟨t⟩ := Hurewicz.SimplexHomotopies.exists_of_vanishes (x := y)
    (p := fun i => i ≤ j) (n := j + 2)
    (fun i _ hi => hv i (by omega)) (fun _ _ hi => (Nat.le_succ _).trans hi)
  have h' : j + 1 ≤ j + 2 := by omega
  let := (BasedSimplex.fillingRelation y (j + 1)).addCommGroup (by omega)
  have hpj : j ≤ j := le_rfl
  let Z : Chains ℤ Y (j + 1) →ₗ[ℤ] BasedSimplex.HomotopyClasses y (j + 1) :=
    linearExtend fun s => (Hurewicz.SimplexHomotopies.basedEndpoint t h' hpj s).homotopyClass
  have E : Z.comp (Chains.boundary ℤ (j + 1)) = 0 := by
    apply Chains.hom_ext
    intro s
    let F : Fin (j + 3) → BasedSimplex y (j + 1) := fun i =>
      Hurewicz.SimplexHomotopies.basedEndpoint t h' hpj (s.comp (facet i))
    have t' := BasedSimplex.alternating_sum_eq_zero y (j + 1) (by omega) F
      ⟨Hurewicz.SimplexHomotopies.endpoint t s, fun i =>
        ContinuousMap.ext fun x => t.on_facet _ (by omega) s 1 x i⟩
    rw [LinearMap.comp_apply, boundary_generator, map_sum]
    unfold Z
    simp_rw [map_smul, linearExtend_generator]
    exact t'
  have cls : ∀ f : BasedSimplex y (j + 1), f.homotopyClass = Z (generator f.simplex) := by
    intro f
    refine (Hurewicz.SimplexHomotopies.class_eq_basedEndpoint t h' hpj f).trans ?_
    exact (linearExtend_generator (fun s : C(Simplex (j + 1), Y) =>
      (Hurewicz.SimplexHomotopies.basedEndpoint t h' hpj s).homotopyClass) f.simplex).symm
  have bdry : ∃ b : Chains ℤ Y (j + 1 + 1),
      Chains.boundary ℤ (j + 1) b = generator f₁.simplex - generator f₂.simplex := by
    have hmem := Novikov.HomotopySphere.EvenSurgery.basedCycle_mem y j
    have h0 : (singularComplex ℤ Y).quotientMap (j + 1)
        (⟨_, hmem f₁⟩ - ⟨_, hmem f₂⟩) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 eq
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
    refine ⟨b, hb.trans ?_⟩
    change Novikov.HomotopySphere.EvenSurgery.basedCycle y (j + 1) f₁ -
      Novikov.HomotopySphere.EvenSurgery.basedCycle y (j + 1) f₂ = _
    rw [Novikov.HomotopySphere.EvenSurgery.basedCycle,
      Novikov.HomotopySphere.EvenSurgery.basedCycle, sub_sub_sub_cancel_right]
  have classes : f₁.homotopyClass = f₂.homotopyClass := by
    obtain ⟨b, hb⟩ := bdry
    refine (cls f₁).trans (Eq.trans ?_ (cls f₂).symm)
    have h0 := LinearMap.congr_fun E b
    rw [LinearMap.comp_apply, hb, map_sub, LinearMap.zero_apply] at h0
    exact sub_eq_zero.1 h0
  obtain ⟨H⟩ := BasedSimplex.homotopyClass_eq_iff.1 classes
  have hfac : FactorsThrough (H.toHomotopy.toContinuousMap) (Prod.map id q) := by
    rintro ⟨s, a⟩ ⟨s', b⟩ e
    have es : s = s' := (Prod.ext_iff.1 e).1
    have eq : q a = q b := (Prod.ext_iff.1 e).2
    subst es
    rcases hqi a b eq with hab | ⟨ha, hb⟩
    · rw [hab]
    · exact (H.eq_fst s ha).trans ((f₁.boundary_eq a ha).trans
        ((H.eq_fst s hb).trans (f₁.boundary_eq b hb)).symm)
  have hq' : IsQuotientMap ((ContinuousMap.id I).prodMap q) :=
    (continuous_id.prodMap q.continuous).isClosedMap.isQuotientMap
      (continuous_id.prodMap q.continuous) (surjective_id.prodMap hqs)
  let K : C(I × HandleSphere (j + 1 + 1), Y) := hq'.lift H.toHomotopy.toContinuousMap hfac
  have hK : ∀ s a, K (s, q a) = H (s, a) := fun s a =>
    DFunLike.congr_fun (hq'.lift_comp H.toHomotopy.toContinuousMap hfac) (s, a)
  have last : G₁.Homotopic G := ⟨⟨K, fun z => by
    obtain ⟨a, rfl⟩ := hqs z
    change K (0, q a) = G₁ (q a)
    rw [hK]
    exact H.apply_zero a, fun z => by
    obtain ⟨a, rfl⟩ := hqs z
    change K (1, q a) = G (q a)
    rw [hK]
    exact H.apply_one a⟩⟩
  exact last.trans hG.symm

theorem homotopic_of_sphereImage_eq_of_boundary_null {F : Type*} [TopologicalSpace F]
    [Small.{0} F] {j : ℕ} (hj : 1 ≤ j)
    (null : ∀ m ≤ j + 1, ∀ v : C(SimplexBoundary.boundary m, F),
      ∃ w, v.Homotopic (ContinuousMap.const _ w))
    (G₁ G₂ : C(HandleSphere (j + 1 + 1), F))
    (h : (sphereImage G₁ : Homology ℤ F (j + 1)) = sphereImage G₂) : G₁.Homotopic G₂ := by
  let Z := Shrink.{0} F
  let : TopologicalSpace Z := TopologicalSpace.induced (equivShrink F).symm inferInstance
  let e : Z ≃ₜ F := (equivShrink F).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have nullZ : ∀ m ≤ j + 1, ∀ v : C(SimplexBoundary.boundary m, Z),
      ∃ w, v.Homotopic (ContinuousMap.const _ w) := fun m hm v => by
    obtain ⟨w, hw⟩ := null m hm ((e : C(Z, F)).comp v)
    refine ⟨e.symm w, ?_⟩
    have h := (ContinuousMap.Homotopic.refl (e.symm : C(F, Z))).comp hw
    have h₁ : (e.symm : C(F, Z)).comp ((e : C(Z, F)).comp v) = v :=
      ContinuousMap.ext fun s => e.symm_apply_apply _
    rwa [h₁] at h
  have : Nonempty Z := ⟨e.symm (G₁ (basePoint (j + 1)))⟩
  have : PathConnectedSpace Z := by
    refine ⟨inferInstance, fun a b => ?_⟩
    have two : ∀ s ∈ SimplexBoundary.boundary 1, s = vertex 0 ∨ s = vertex 1 := fun s hs =>
      (Hurewicz.LowDegree.mem_boundary_one s).1 hs
    have : Finite (SimplexBoundary.boundary 1) :=
      ((Set.toFinite {vertex (0 : Fin 2), vertex 1}).subset two).to_subtype
    have mem : ∀ l : Fin 2, vertex l ∈ SimplexBoundary.boundary 1 := fun l => by
      refine (Hurewicz.LowDegree.mem_boundary_one _).2 ?_
      fin_cases l
      · exact Or.inl rfl
      · exact Or.inr rfl
    classical
    let v : C(SimplexBoundary.boundary 1, Z) :=
      ⟨fun s => if s.1 = vertex 0 then a else b, continuous_of_discreteTopology⟩
    obtain ⟨w, ⟨H⟩⟩ := nullZ 1 (by omega) v
    have h₀ : v ⟨vertex 0, mem 0⟩ = a := ite_eq_left rfl
    have h₁ : v ⟨vertex 1, mem 1⟩ = b := by
      refine ite_eq_right fun h => ?_
      have h' := congrFun (congrArg Subtype.val h) 1
      change (Pi.single 1 1 : Fin 2 → ℝ) 1 = (Pi.single 0 1 : Fin 2 → ℝ) 1 at h'
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h'
      exact one_ne_zero h'
    have P := H.evalAt ⟨vertex 0, mem 0⟩
    have Q := H.evalAt ⟨vertex 1, mem 1⟩
    exact ⟨(P.cast h₀.symm rfl).trans (Q.cast h₁.symm rfl).symm⟩
  have pi : ∀ i, 0 < i → i < j + 1 → ∀ z : Z, Subsingleton (HomotopyGroup.Pi i Z z) := by
    intro i h0 hi z
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    exact subsingleton_pi_of_boundary_null l (nullZ (l + 2) (by omega)) z
  have : SimplyConnectedSpace Z :=
    Novikov.HomotopySphere.EvenSurgery.simplyConnectedSpace_of_subsingleton_pi
      (pi 1 one_pos (by omega))
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  have hv : ∀ i < j + 1, Hurewicz.Vanishes z i := by
    intro i hi
    cases i with
    | zero => exact Hurewicz.LowDegree.vanishes_zero
    | succ i =>
      have := pi (i + 1) i.succ_pos hi z
      exact vanishes_of_subsingleton (i + 1)
  have hH : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology ℤ Z i) := fun i h0 hi => by
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    exact Novikov.HomotopySphere.EvenSurgery.subsingleton_homology_of_vanishes z (j + 1) hv l hi
  have image : ∀ G : C(HandleSphere (j + 1 + 1), F),
      (sphereImage ((e.symm : C(F, Z)).comp G) : Homology ℤ Z (j + 1)) =
        Homology.map ℤ (e.symm : C(F, Z)) (j + 1) (sphereImage G) := fun G =>
    LinearMap.congr_fun (Homology.map_comp ℤ G (e.symm : C(F, Z)) (j + 1)) (sphereClass (j + 1))
  have key := homotopic_of_sphereImage_eq_zero_level j hj hH
    ((e.symm : C(F, Z)).comp G₁) ((e.symm : C(F, Z)).comp G₂)
    ((image G₁).trans ((congrArg _ h).trans (image G₂).symm))
  have back : ∀ G : C(HandleSphere (j + 1 + 1), F),
      (e : C(Z, F)).comp ((e.symm : C(F, Z)).comp G) = G := fun G =>
    ContinuousMap.ext fun s => e.apply_symm_apply _
  have res := (ContinuousMap.Homotopic.refl (e : C(Z, F))).comp key
  rwa [back, back] at res

end Sphere

end Novikov.WallSurgery.Odd
