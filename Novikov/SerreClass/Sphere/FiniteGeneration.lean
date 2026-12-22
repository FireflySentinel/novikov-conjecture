module

public import Novikov.SerreClass.Sphere.Tower
public import Novikov.HomotopySphere.OddSurgery.SphereHomology
public import Novikov.HomotopySphere.OddSurgery.Comparison
public import Novikov.SerreClass.Sphere.SphereHomology
public import Novikov.SmoothCobordism.Slide.Sphere
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

noncomputable section

open Set
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u

structure ConnectedCover (X : Type u) [TopologicalSpace X] (x : X) (j : ℕ) where
  F : Type u
  [top : TopologicalSpace F]
  [connected : PathConnectedSpace F]
  point : F
  homology : ∀ n, HFG ℤ F n
  below : ∀ i < j, Subsingleton (π_ (i + 1) F point)
  above : ∀ i, j ≤ i → Nonempty (π_ (i + 1) F point ≃* π_ (i + 1) X x)

attribute [instance] ConnectedCover.top ConnectedCover.connected

theorem exists_connectedCover {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (h1 : Subsingleton (π_ 1 X x)) (hX : ∀ n, HFG ℤ X n) (j : ℕ) (hj : 1 ≤ j) :
    Nonempty (ConnectedCover X x j) := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨{ F := X, point := x, homology := hX, below := fun i hi => ?_,
              above := fun i _ => ⟨MulEquiv.refl _⟩ }⟩
    obtain rfl : i = 0 := by omega
    exact h1
  | succ j hj ih =>
    obtain ⟨C⟩ := ih
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have comm : ∀ a b : π_ (k + 1 + 1) C.F C.point, a * b = b * a := fun a b => mul_comm a b
    have fg : Group.FG (π_ (k + 1 + 1) C.F C.point) :=
      fg_pi_of_connected (k + 1) C.F C.point C.below C.homology comm
    let f := Killed.inclusion (k + 1 + 1) (TopCat.of C.F)
    let Y := Killed (k + 1 + 1) (TopCat.of C.F)
    have : PathConnectedSpace (TopCat.of C.F) := inferInstanceAs (PathConnectedSpace C.F)
    have pcY : PathConnectedSpace Y := Killed.pathConnectedSpace
    have iso : ∀ i, i ≤ k + 1 → Function.Bijective (homotopyGroupMap f C.point i) := fun i hi =>
      Killed.bijective_homotopyGroupMap (n := k + 1 + 1) (Z := TopCat.of C.F) C.point i
        (by omega)
    have high : ∀ i, k + 1 < i → Subsingleton (π_ (i + 1) Y (f C.point)) := by
      intro i hi
      have h := Killed.subsingleton_homotopyGroup (n := k + 1 + 1) (Z := TopCat.of C.F) C.point
        (i - (k + 1) - 1)
      have e : k + 1 + 1 + 1 + (i - (k + 1) - 1) = i + 1 := by omega
      rwa [e] at h
    have trivY : ∀ i, i ≠ k + 1 → Subsingleton (π_ (i + 1) Y (f C.point)) := by
      intro i hi
      rcases Nat.lt_or_gt_of_ne hi with h | h
      · have : Subsingleton (π_ (i + 1) C.F C.point) := C.below i h
        exact (Equiv.ofBijective _ (iso i h.le)).symm.subsingleton
      · exact high i h
    have fgY : Group.FG (π_ (k + 1 + 1) Y (f C.point)) := by
      have := fg
      exact Group.fg_of_surjective (f := homotopyGroupMap f C.point (k + 1)) (iso _ le_rfl).2
    have commY : ∀ a b : π_ (k + 1 + 1) Y (f C.point), a * b = b * a := fun a b => mul_comm a b
    have homY : ∀ n, HFG ℤ Y n :=
      hfg_of_single_homotopyGroup (k + 1) Y (f C.point) trivY fgY commY
    let p := pathEnd f
    let s := pathSection f
    let e := s C.point
    have hp : IsSerreFibration p := isSerreFibration_pathEnd f
    have pc : PathConnectedSpace (MappingPathSpace f) := pathConnectedSpace_mappingPathSpace f
    have sb : ∀ i, Function.Bijective (homotopyGroupMap s C.point i) := fun i =>
      bijective_homotopyGroupMap_pathSection f C.point i
    have comp : ∀ i a, homotopyGroupMap p e i (homotopyGroupMap s C.point i a) =
        homotopyGroupMap f C.point i a := fun i a => homotopyGroupMap_pathEnd f C.point i a
    have pinj : ∀ i, i ≤ k + 1 → Function.Injective (homotopyGroupMap p e i) := by
      intro i hi a b h
      obtain ⟨a', rfl⟩ := (sb i).2 a
      obtain ⟨b', rfl⟩ := (sb i).2 b
      rw [comp, comp] at h
      rw [(iso i hi).1 h]
    have psurj : ∀ i, i ≤ k + 1 + 1 → Function.Surjective (homotopyGroupMap p e i) := by
      intro i hi b
      by_cases h : i ≤ k + 1
      · obtain ⟨a, ha⟩ := (iso i h).2 b
        exact ⟨homotopyGroupMap s C.point i a, (comp i a).trans ha⟩
      · have : Subsingleton (π_ (i + 1) Y (p e)) := high i (by omega)
        exact ⟨1, Subsingleton.elim _ _⟩
    have t1 : Subsingleton (π_ 1 Y (p e)) := trivY 0 (by omega)
    have : SimplyConnectedSpace Y := by
      refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun z γ => ?_⟩
      have triv : Subsingleton (Path.Homotopic.Quotient (p e) (p e)) :=
        ((homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).trans
          CategoryTheory.End.homEquiv).symm.subsingleton
      obtain ⟨α⟩ := PathConnectedSpace.joined (p e) z
      have h : ((α.trans γ).trans α.symm).Homotopic (Path.refl (p e)) :=
        Path.Homotopic.Quotient.eq.mp (Subsingleton.elim _ _)
      have q := Path.Homotopic.Quotient.eq.mpr h
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_refl] at q
      refine Path.Homotopic.Quotient.eq.mp ?_
      rw [Path.Homotopic.Quotient.mk_refl]
      have q' := congrArg (fun c => (Path.Homotopic.Quotient.mk α).symm.trans
        (c.trans (Path.Homotopic.Quotient.mk α))) q
      simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk α).symm
          (Path.Homotopic.Quotient.mk α)] using q'
    have fc : PathConnectedSpace (Fibre p e) := pathConnectedSpace_fibre hp
    have hpath : ∀ z, p z = p e → ∃ γ : Path z e, ∀ t, p (γ t) = p e := by
      intro z hz
      obtain ⟨γ⟩ := fc.joined ⟨z, hz⟩ (fibreBase p e)
      exact ⟨γ.map continuous_subtype_val, fun t => (γ t).2⟩
    have homE : ∀ n, HFG ℤ (MappingPathSpace f) n := fun n =>
      hfg_of_homotopyRetract (pathSection f) (pathRetraction f) ⟨pathShrink f⟩ n (C.homology n)
    have homF : ∀ n, HFG ℤ (Fibre p e) n := hfg_fibre hp hpath homE homY
    have trivF : ∀ i < k + 1 + 1, Subsingleton (π_ (i + 1) (Fibre p e) (fibreBase p e)) :=
      fun i hi => subsingleton_homotopyGroup_fibre hp i (pinj i (by omega))
        (psurj (i + 1) (by omega))
    have isoF : ∀ i, k + 1 + 1 ≤ i →
        Nonempty (π_ (i + 1) (Fibre p e) (fibreBase p e) ≃* π_ (i + 1) X x) := by
      intro i hi
      have z1 : Subsingleton (π_ (i + 1) Y (p e)) := high i (by omega)
      have z2 : Subsingleton (π_ (i + 2) Y (p e)) := high (i + 1) (by omega)
      let φ := fibreMap (p := p) (e := e) i
      have surj : Function.Surjective φ := fun a =>
        hp.exact_total i a (Subsingleton.elim _ _)
      have inj : Function.Injective φ := by
        refine (injective_iff_map_eq_one φ).mpr fun a ha => ?_
        obtain ⟨Φ, hΦ⟩ := exists_injective_fibreKer (e := e) hp i
        have : Subsingleton (π_ (i + 2) Y (p e) ⧸ (homotopyGroupMap p e (i + 1)).range) :=
          Quot.Subsingleton
        have h : (⟨a, ha⟩ : (fibreMap (p := p) (e := e) i).ker) = 1 := hΦ (Subsingleton.elim _ _)
        exact congrArg Subtype.val h
      obtain ⟨g⟩ := C.above i (by omega)
      exact ⟨(MulEquiv.ofBijective φ ⟨inj, surj⟩).trans
        ((MulEquiv.ofBijective (homotopyGroupMap s C.point i) (sb i)).symm.trans g)⟩
    exact ⟨{ F := Fibre p e, point := fibreBase p e, homology := homF, below := trivF,
             above := isoF }⟩

theorem fg_homotopyGroup_of_simplyConnected {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) (h1 : Subsingleton (π_ 1 X x)) (hX : ∀ n, HFG ℤ X n)
    (n : ℕ) : Group.FG (π_ (n + 1) X x) := by
  cases n with
  | zero => infer_instance
  | succ n =>
    obtain ⟨C⟩ := exists_connectedCover x h1 hX (n + 1) (by omega)
    have fg := fg_pi_of_connected (n + 1) C.F C.point C.below C.homology
      (fun a b => mul_comm a b)
    obtain ⟨g⟩ := C.above (n + 1) le_rfl
    exact Group.fg_of_surjective (f := g.toMonoidHom) g.surjective

abbrev Sphere (k : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

theorem pathConnectedSpace_sphere {k : ℕ} (hk : 1 ≤ k) : PathConnectedSpace (Sphere k) := by
  refine isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere ?_ _ zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < k + 1)

theorem hfg_sphere {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : HFG ℤ (Sphere k) n := by
  have := pathConnectedSpace_sphere hk
  cases n with
  | zero =>
    obtain ⟨x⟩ := (inferInstance : Nonempty (Sphere k))
    exact hfg_zero x
  | succ n =>
    rw [hfg_iff_integralHomology]
    have e := HomotopySphere.OddSurgery.homologyEquiv (Sphere k) (n + 1)
    suffices Module.Finite ℤ (OAI.Topology.SingularHomology.Homology ℤ (Sphere k) (n + 1)) from
      Module.Finite.equiv e.symm
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    by_cases h : n = m
    · subst h
      have cyc := HomotopySphere.OddSurgery.isAddCyclic_homology_sphere (n + 1) (by omega)
      obtain ⟨g, hg⟩ := cyc.exists_generator
      refine ⟨⟨{g}, eq_top_iff.mpr fun a _ => ?_⟩⟩
      obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg a)
      exact Submodule.smul_mem _ z (Submodule.subset_span (Finset.mem_singleton_self g))
    · have := subsingleton_homology_sphere ℤ m n (by omega)
      infer_instance

theorem fg_homotopyGroup_sphere {k : ℕ} (hk : 2 ≤ k) (x : Sphere k) (n : ℕ) :
    Group.FG (π_ (n + 1) (Sphere k) x) := by
  have := pathConnectedSpace_sphere (show 1 ≤ k by omega)
  have h1 : Subsingleton (π_ 1 (Sphere k) x) := by
    have : SimplyConnectedSpace (Sphere k) :=
      SmoothCobordism.Slide.simplyConnectedSpace_sphere
        (by rw [finrank_euclideanSpace_fin]; omega)
    have h : Subsingleton (Path.Homotopic.Quotient x x) := inferInstance
    exact @Equiv.subsingleton _ _ ((homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).trans
      CategoryTheory.End.homEquiv) h
  exact fg_homotopyGroup_of_simplyConnected x h1 (hfg_sphere (by omega)) n

end Novikov.Serre
