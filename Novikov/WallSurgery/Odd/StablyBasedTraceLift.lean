module

public import Novikov.WallSurgery.Odd.StablyBasedTraceCover
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

theorem relative_inducedMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (U : Set X) (V : Set Y) (W : Set Z)
    (hf : MapsTo f U V) (hg : MapsTo g V W) :
    Relative.inducedMap ℤ U W (g.comp f) (hg.comp hf) =
      (Relative.inducedMap ℤ V W g hg).comp (Relative.inducedMap ℤ U V f hf) := by
  refine ChainMap.ext (funext fun n => LinearMap.ext fun x => ?_)
  obtain ⟨c, rfl⟩ := (supportedComplex ℤ U).shortExact.surjective n x
  exact congrArg ((supportedComplex ℤ W).projection.f n)
    (DFunLike.congr_fun (congrFun (congrArg ChainMap.f (inducedMap_comp ℤ f g)) n) c)

theorem relative_homologyMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (U : Set X) (V : Set Y) (W : Set Z)
    (hf : MapsTo f U V) (hg : MapsTo g V W) (n : ℕ) (h : C(X, Z)) (e : g.comp f = h)
    (hh : MapsTo h U W) (x : Relative.Homology ℤ U n) :
    (Relative.inducedMap ℤ V W g hg).homologyMap n
        ((Relative.inducedMap ℤ U V f hf).homologyMap n x) =
      (Relative.inducedMap ℤ U W h hh).homologyMap n x := by
  subst e
  rw [relative_inducedMap_comp f g U V W hf hg, ChainMap.homologyMap_comp]
  rfl

section Lift

variable {W E Γ : Type u} [TopologicalSpace W] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] (p : C(E, W))

theorem exists_lifted_deformation (hp : IsCoveringMap p) (T : Set W) (D : C(I × T, T))
    (D0 : ∀ y, D (0, y) = y) :
    ∃ H : C(I × (p ⁻¹' T), p ⁻¹' T), (∀ e, H (0, e) = e) ∧
      ∀ l e, p (H (l, e)).1 = (D (l, ⟨p e.1, e.2⟩)).1 := by
  let q : C(p ⁻¹' T, T) := ⟨fun e => ⟨p e.1, e.2⟩,
    (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let F : C(I × (p ⁻¹' T), W) :=
    ⟨fun w => (D (w.1, q w.2)).1, continuous_subtype_val.comp (D.continuous.comp
      (continuous_fst.prodMk (q.continuous.comp continuous_snd)))⟩
  let f : C(p ⁻¹' T, E) := ⟨Subtype.val, continuous_subtype_val⟩
  have h0 : ∀ a, F (0, a) = p (f a) := fun a => congrArg Subtype.val (D0 (q a))
  let L := hp.liftHomotopy F f h0
  have lifts (l : I) (e : p ⁻¹' T) : p (L (l, e)) = (D (l, q e)).1 :=
    congrFun (hp.liftHomotopy_lifts F f h0) (l, e)
  have mem (l : I) (e : p ⁻¹' T) : L (l, e) ∈ p ⁻¹' T := by
    change p (L (l, e)) ∈ T
    rw [lifts]
    exact (D (l, q e)).2
  refine ⟨⟨fun w => ⟨L w, mem w.1 w.2⟩, L.continuous.subtype_mk _⟩, fun e => ?_, lifts⟩
  exact Subtype.ext (hp.liftHomotopy_zero F f h0 e)

theorem quasiIso_of_deformation (hp : IsCoveringMap p) (S T U : Set W) (hST : S ⊆ T)
    (D : C(I × T, T)) (D0 : ∀ y, D (0, y) = y) (D1 : ∀ y, (D (1, y)).1 ∈ S)
    (DS : ∀ l y, y.1 ∈ S → (D (l, y)).1 ∈ S) (DU : ∀ l y, y.1 ∈ U → (D (l, y)).1 ∈ U) :
    let ι : C(p ⁻¹' S, p ⁻¹' T) := ⟨inclusion (preimage_mono hST), continuous_inclusion _⟩
    (inducedMap ℤ ι).QuasiIso ∧
      (Relative.inducedMap ℤ (Subtype.val ⁻¹' (p ⁻¹' U)) (Subtype.val ⁻¹' (p ⁻¹' U)) ι
        (fun _ h => h)).QuasiIso := by
  intro ι
  obtain ⟨H, H0, lifts⟩ := exists_lifted_deformation p hp T D D0
  have m1 (e : p ⁻¹' T) : (H (1, e)).1 ∈ p ⁻¹' S := by
    change p (H (1, e)).1 ∈ S
    rw [lifts]
    exact D1 _
  have mS (l : I) (e : p ⁻¹' T) (he : p e.1 ∈ S) : p (H (l, e)).1 ∈ S := by
    rw [lifts]
    exact DS _ _ he
  have mU (l : I) (e : p ⁻¹' T) (he : p e.1 ∈ U) : p (H (l, e)).1 ∈ U := by
    rw [lifts]
    exact DU _ _ he
  let g : C(p ⁻¹' T, p ⁻¹' S) := ⟨fun e => ⟨(H (1, e)).1, m1 e⟩,
    (continuous_subtype_val.comp (H.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let A : (g.comp ι).Homotopy (ContinuousMap.id _) :=
    { toFun := fun w => ⟨(H (unitInterval.symm w.1, ι w.2)).1, mS _ (ι w.2) w.2.2⟩
      continuous_toFun := (continuous_subtype_val.comp (H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (ι.continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun e => Subtype.ext (by
        change (H (unitInterval.symm 0, ι e)).1 = (H (1, ι e)).1
        rw [unitInterval.symm_zero])
      map_one_left := fun e => Subtype.ext (by
        change (H (unitInterval.symm 1, ι e)).1 = e.1
        rw [unitInterval.symm_one, H0]
        rfl) }
  let B : (ι.comp g).Homotopy (ContinuousMap.id _) :=
    { toFun := fun w => H (unitInterval.symm w.1, w.2)
      continuous_toFun := H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun e => by
        change H (unitInterval.symm 0, e) = ι (g e)
        rw [unitInterval.symm_zero]
        rfl
      map_one_left := fun e => by
        change H (unitInterval.symm 1, e) = e
        rw [unitInterval.symm_one, H0] }
  refine ⟨Homology.quasiIso_of_homotopy_inverse ℤ ι g ⟨A⟩ ⟨B⟩, ?_⟩
  exact quasiIso_relative_of_pairEquiv ι g _ _ _
    (fun e he => mU 1 e he) A (fun l e he => mU _ (ι e) he) B (fun l e he => mU _ e he)

end Lift

end Novikov.WallSurgery.Odd
