module

public import OAI.DifferentialTopology.AmbientTransversality
public import Novikov.SmoothCobordism.SphereSum.Move
public import Novikov.SmoothCobordism.Whitney.Defs

@[expose] public section

noncomputable section

open Set Function Filter Topology Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism.Whitney SmoothCobordism.SphereSum

theorem exists_isotopy_transverse_pair {EV V : Type*} [NormedAddCommGroup EV]
    [NormedSpace ℝ EV] [FiniteDimensional ℝ EV] [TopologicalSpace V] [ChartedSpace EV V]
    [IsManifold 𝓘(ℝ, EV) ∞ V] [T2Space V] [SecondCountableTopology V] [Nonempty V]
    {m l : ℕ} {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N] [IsManifold (𝓡 l) ∞ N]
    [CompactSpace N] [T2Space N] [SecondCountableTopology N] [Nonempty N]
    (hdim : m + l ≤ finrank ℝ EV) {g₁ g₂ : M → V} (hg₁ : ContMDiff (𝓡 m) 𝓘(ℝ, EV) ∞ g₁)
    (hg₂ : ContMDiff (𝓡 m) 𝓘(ℝ, EV) ∞ g₂) {f : N → V} (hf : ContMDiff (𝓡 l) 𝓘(ℝ, EV) ∞ f) :
    ∃ F : Isotopy V V,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V) ∧
      F.slice 0 = Homeomorph.refl V ∧ IsCompact F.support ∧
      IsTransverse (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin l)) 𝓘(ℝ, EV)
        (F.slice 1 ∘ g₁) f ∧
      IsTransverse (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin l)) 𝓘(ℝ, EV)
        (F.slice 1 ∘ g₂) f := by
  obtain ⟨A⟩ := nonempty_ambient (EV := EV) (V := V)
  obtain ⟨AM⟩ := nonempty_ambient (EV := EuclideanSpace ℝ (Fin m)) (V := M)
  obtain ⟨AN⟩ := nonempty_ambient (EV := EuclideanSpace ℝ (Fin l)) (V := N)
  let _ := A.copyRetract
  let _ := AM.copyRetract
  let _ := AN.copyRetract
  have : CompactSpace AM.Copy := (copyHomeomorph AM).compactSpace
  let P (g : M → V) : AM.Copy → A.Copy := fun z => A.toCopy (g (AM.ofCopy z))
  let q : AN.Copy → A.Copy := fun z => A.toCopy (f (AN.ofCopy z))
  have hPc (g : M → V) (hg : ContMDiff (𝓡 m) 𝓘(ℝ, EV) ∞ g) : Continuous (P g) :=
    A.continuous_toCopy.comp (hg.continuous.comp (copyHomeomorph AM).symm.continuous)
  have hK : IsCompact (range (P g₁) ∪ range (P g₂)) :=
    (isCompact_range (hPc g₁ hg₁)).union (isCompact_range (hPc g₂ hg₂))
  obtain ⟨-, e, -, he, hG⟩ := (frequently_transverse_isotopy (Y := A.Copy)
    (A := {⟨AM.Copy, P g₁⟩, ⟨AM.Copy, P g₂⟩}) (B := {⟨AN.Copy, q⟩}) hK
    (univ_mem : univ ∈ 𝓝ˢ (range (P g₁) ∪ range (P g₂)))
    ((countable_singleton _).insert _) (countable_singleton _)).exists
  obtain ⟨F, hF, hF0, hFc, -, hF1⟩ := exists_isotopy_of_isAmbientIsotopyEnd A (U := univ) e he
  refine ⟨F, hF, hF0, hFc, ?_⟩
  have key (g : M → V) (hg : ContMDiff (𝓡 m) 𝓘(ℝ, EV) ∞ g)
      (hmem : (⟨AM.Copy, P g⟩ : ParametrizedMap A.Copy) ∈
        ({⟨AM.Copy, P g₁⟩, ⟨AM.Copy, P g₂⟩} : Set (ParametrizedMap A.Copy)))
      (hsub : range (P g) ⊆ range (P g₁) ∪ range (P g₂)) :
      IsTransverse (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin l)) 𝓘(ℝ, EV)
        (F.slice 1 ∘ g) f := by
    intro x z hxz
    set h : M → V := F.slice 1 ∘ g with hh
    have hhs : ContMDiff (𝓡 m) 𝓘(ℝ, EV) ∞ h :=
      (Novikov.Isotopy.contMDiff_slice (I := 𝓘(ℝ, EV)) F hF 1).1.comp hg
    have : Nonempty AM.Copy := ⟨AM.toCopy x⟩
    have : Nonempty AN.Copy := ⟨AN.toCopy z⟩
    have hamb (b : M → V) : ambientMap (P b) = A.e ∘ b ∘ AM.retract := by
      rw [ambientMap_eq_comp]
      funext w
      change A.e (b (AM.retract (AM.e (AM.retract w)))) = A.e (b (AM.retract w))
      rw [AM.retract_e]
    have hamq : ambientMap q = A.e ∘ f ∘ AN.retract := by
      rw [ambientMap_eq_comp]
      funext w
      change A.e (f (AN.retract (AN.e (AN.retract w)))) = A.e (f (AN.retract w))
      rw [AN.retract_e]
    have hsx : DifferentialTopology.SmoothAt (P g) (AM.toCopy x) := by
      change SmoothNear (ambientMap (P g)) (AM.e x)
      rw [hamb]
      exact (AM.contMDiffAt_retract x).mono fun w hw =>
        (A.contMDiff.contMDiffAt.comp w (hg.contMDiffAt.comp w hw)).contDiffAt
    have hsz : DifferentialTopology.SmoothAt q (AN.toCopy z) := by
      change SmoothNear (ambientMap q) (AN.e z)
      rw [hamq]
      exact (AN.contMDiffAt_retract z).mono fun w hw =>
        (A.contMDiff.contMDiffAt.comp w (hf.contMDiffAt.comp w hw)).contDiffAt
    have hPg : ⇑e ∘ P g = P h := funext fun w => by
      change e (A.toCopy (g (AM.ofCopy w))) = A.toCopy (F.slice 1 (g (AM.ofCopy w)))
      rw [hF1]
      exact ((copyHomeomorph A).apply_symm_apply _).symm
    have himg : e (P g (AM.toCopy x)) = q (AN.toCopy z) := by
      change (⇑e ∘ P g) (AM.toCopy x) = _
      rw [hPg]
      change A.toCopy (h (AM.ofCopy (AM.toCopy x))) = A.toCopy (f (AN.ofCopy (AN.toCopy z)))
      rw [AM.ofCopy_toCopy, AN.ofCopy_toCopy, hxz]
    have T : TransverseAt (⇑e ∘ P g) q (AM.toCopy x) (AN.toCopy z) := by
      refine hG _ hmem _ (mem_singleton _) (AM.toCopy x) (AN.toCopy z) hsx hsz
        (hsub (mem_range_self _)) ?_ himg
      rw [AM.localDim_copy, AN.localDim_copy, A.localDim_copy, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]
      exact hdim
    intro v
    have hD {d : ℕ} {Q : Type} [TopologicalSpace Q]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) Q] [IsManifold (𝓡 d) ∞ Q]
        (AQ : Ambient (EuclideanSpace ℝ (Fin d)) Q) (b : Q → V)
        (hb : ContMDiff (𝓡 d) 𝓘(ℝ, EV) ∞ b) (y : Q) (u : EuclideanSpace ℝ (Fin AQ.N)) :
        ∃ a : EuclideanSpace ℝ (Fin d),
          fderiv ℝ (A.e ∘ b ∘ AQ.retract) (AQ.e y) u =
            (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
              mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (b y))
              ((show EuclideanSpace ℝ (Fin d) →L[ℝ] EV from mfderiv (𝓡 d) 𝓘(ℝ, EV) b y) a) := by
      have hr : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin AQ.N)) (𝓡 d) AQ.retract (AQ.e y) :=
        ((AQ.contMDiffAt_retract y).self_of_nhds).mdifferentiableAt (by simp)
      have key : ∀ w : Q, AQ.retract (AQ.e y) = w → ∃ a : EuclideanSpace ℝ (Fin d),
          fderiv ℝ (A.e ∘ b ∘ AQ.retract) (AQ.e y) u =
            (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
              mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (b w))
              ((show EuclideanSpace ℝ (Fin d) →L[ℝ] EV from mfderiv (𝓡 d) 𝓘(ℝ, EV) b w) a) := by
        rintro w rfl
        refine ⟨(show EuclideanSpace ℝ (Fin AQ.N) →L[ℝ] EuclideanSpace ℝ (Fin d) from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin AQ.N)) (𝓡 d) AQ.retract (AQ.e y)) u, ?_⟩
        have hbd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, EV) b (AQ.retract (AQ.e y)) :=
          hb.mdifferentiableAt (by simp)
        have hAe : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e
            (b (AQ.retract (AQ.e y))) := A.contMDiff.mdifferentiableAt (by simp)
        have h1 := mfderiv_comp (AQ.e y) (g := A.e ∘ b) (f := AQ.retract)
          (hAe.comp (AQ.retract (AQ.e y)) hbd) hr
        have h2 := mfderiv_comp (AQ.retract (AQ.e y)) (g := A.e) (f := b) hAe hbd
        rw [mfderiv_eq_fderiv] at h1
        refine (DFunLike.congr_fun h1 u).trans ?_
        exact DFunLike.congr_fun h2 _
      exact key y (AQ.retract_e y)
    have htan : tangentSpace ((⇑e ∘ P g) (AM.toCopy x)) = A.tangent (h x) := by
      rw [hPg]
      change tangentSpace (A.toCopy (h (AM.ofCopy (AM.toCopy x)))) = _
      rw [AM.ofCopy_toCopy, A.tangentSpace_copy]
    obtain ⟨u, u', hu⟩ := T.spansTangent ((show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
      mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (h x)) v)
      (htan ▸ ⟨v, rfl⟩)
    obtain ⟨a, ha⟩ := hD AM h hhs x u
    obtain ⟨b, hb⟩ := hD AN f hf z u'
    have h1 : differential (⇑e ∘ P g) (AM.toCopy x) u =
        fderiv ℝ (A.e ∘ h ∘ AM.retract) (AM.e x) u := by
      rw [hPg, ← hamb]
      rfl
    have h2 : differential q (AN.toCopy z) u' = fderiv ℝ (A.e ∘ f ∘ AN.retract) (AN.e z) u' := by
      rw [← hamq]
      rfl
    rw [h1, h2, ha, hb, ← hxz] at hu
    refine ⟨(a, -b), A.injective_mfderiv (h x) ?_⟩
    refine Eq.trans ?_ hu
    change (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
        mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (h x))
        ((show EuclideanSpace ℝ (Fin m) →L[ℝ] EV from mfderiv (𝓡 m) 𝓘(ℝ, EV) h x) a +
          (show EuclideanSpace ℝ (Fin l) →L[ℝ] EV from mfderiv (𝓡 l) 𝓘(ℝ, EV) f z) (-b)) = _
    rw [map_neg, ← sub_eq_add_neg, map_sub]
  exact ⟨key g₁ hg₁ (mem_insert _ _) subset_union_left,
    key g₂ hg₂ (mem_insert_of_mem _ (mem_singleton _)) subset_union_right⟩

end Novikov.HomotopySphere.EvenSurgery
