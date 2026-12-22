module

public import Novikov.WallSurgery.Tori.PastedLift
public import Novikov.WallSurgery.Odd.TubeSheets

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall (OrientedGroupRing)
open _root_.Novikov.SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Even (UniversalCover Cover)
open _root_.Novikov.WallSurgery.Odd (offMap liftOff relationsOff mem_relationsOff sphereImage
  FramedTube coreUnion meridian parallel map_op_smul_of_equivariant map_sphereImage)

universe u v

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {U : UniversalCover π Y}
  {M M' N : Type u} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N]
  {φ : C(M, Y)} {φ' : C(M', Y)} {ψ : C(N, Y)}

theorem liftOff_comp_coverOffOf {j : ℕ} (l : C(Cover U φ, Cover U ψ)) (K : Set M) (L : Set N)
    (h : ∀ x : Cover U φ, x.1.1 ∉ K → (l x).1.1 ∉ L)
    (a : C(HandleSphere (j + 1), Cover U φ)) (ha : ∀ z, (a z).1.1 ∈ Kᶜ)
    (b : C(HandleSphere (j + 1), Cover U ψ)) (hb : ∀ z, (b z).1.1 ∈ Lᶜ) (e : b = l.comp a) :
    liftOff L b hb = (coverOffOf l K L h).comp (liftOff K a ha) := by
  refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
  · exact congrArg (fun q : Cover U ψ => q.1.1) (DFunLike.congr_fun e z)
  · exact congrArg (fun q : Cover U ψ => q.1.2) (DFunLike.congr_fun e z)

theorem relationsOff_append {j r r' : ℕ} (w : π →* ℤˣ)
    (l : C(Cover U φ, Cover U ψ)) (l' : C(Cover U φ', Cover U ψ))
    (hl : ∀ (g : π) x, l (g • x) = g • l x) (hl' : ∀ (g : π) x, l' (g • x) = g • l' x)
    (f : Fin r → FramedTube U φ j) (f' : Fin r' → FramedTube U φ' j)
    (g : Fin (r + r') → FramedTube U ψ j)
    (hg : ∀ i, g (Fin.castAdd r' i) = l.comp (f i))
    (hg' : ∀ i, g (Fin.natAdd r i) = l'.comp (f' i))
    (h : ∀ x : Cover U φ, x.1.1 ∉ coreUnion f → (l x).1.1 ∉ coreUnion g)
    (h' : ∀ x : Cover U φ', x.1.1 ∉ coreUnion f' → (l' x).1.1 ∉ coreUnion g)
    (hbij : Bijective fun p : Homology ℤ (Cover U (offMap φ (coreUnion f))) j ×
        Homology ℤ (Cover U (offMap φ' (coreUnion f'))) j =>
      (inducedMap ℤ (coverOffOf l (coreUnion f) (coreUnion g) h)).homologyMap j p.1 +
        (inducedMap ℤ (coverOffOf l' (coreUnion f') (coreUnion g) h')).homologyMap j p.2)
    (hfm : ∀ t a, ((Sum.elim (fun i => (f i).comp (meridian j))
      (fun i => (f i).comp (parallel j)) t) a).1.1 ∈ (coreUnion f)ᶜ)
    (hfm' : ∀ t a, ((Sum.elim (fun i => (f' i).comp (meridian j))
      (fun i => (f' i).comp (parallel j)) t) a).1.1 ∈ (coreUnion f')ᶜ)
    (hgm : ∀ t a, ((Sum.elim (fun i => (g i).comp (meridian j))
      (fun i => (g i).comp (parallel j)) t) a).1.1 ∈ (coreUnion g)ᶜ)
    (x : Fin (r + r') ⊕ Fin (r + r') → OrientedGroupRing w) :
    x ∈ relationsOff w (coreUnion g) (Sum.elim (fun i => (g i).comp (meridian j))
        (fun i => (g i).comp (parallel j))) hgm ↔
      x ∘ Sum.map (Fin.castAdd r') (Fin.castAdd r') ∈ relationsOff w (coreUnion f)
          (Sum.elim (fun i => (f i).comp (meridian j)) (fun i => (f i).comp (parallel j))) hfm ∧
        x ∘ Sum.map (Fin.natAdd r) (Fin.natAdd r) ∈ relationsOff w (coreUnion f')
          (Sum.elim (fun i => (f' i).comp (meridian j)) (fun i => (f' i).comp (parallel j)))
          hfm' := by
  set bf : Fin r ⊕ Fin r → C(HandleSphere (j + 1), Cover U φ) :=
    Sum.elim (fun i => (f i).comp (meridian j)) (fun i => (f i).comp (parallel j)) with hbf
  set bf' : Fin r' ⊕ Fin r' → C(HandleSphere (j + 1), Cover U φ') :=
    Sum.elim (fun i => (f' i).comp (meridian j)) (fun i => (f' i).comp (parallel j)) with hbf'
  set bg : Fin (r + r') ⊕ Fin (r + r') → C(HandleSphere (j + 1), Cover U ψ) :=
    Sum.elim (fun i => (g i).comp (meridian j)) (fun i => (g i).comp (parallel j)) with hbg
  have e₁ : ∀ s, bg (Sum.map (Fin.castAdd r') (Fin.castAdd r') s) = l.comp (bf s) := by
    rintro (i | i)
    · change (g (Fin.castAdd r' i)).comp (meridian j) = l.comp ((f i).comp (meridian j))
      rw [hg]
      rfl
    · change (g (Fin.castAdd r' i)).comp (parallel j) = l.comp ((f i).comp (parallel j))
      rw [hg]
      rfl
  have e₂ : ∀ s, bg (Sum.map (Fin.natAdd r) (Fin.natAdd r) s) = l'.comp (bf' s) := by
    rintro (i | i)
    · change (g (Fin.natAdd r i)).comp (meridian j) = l'.comp ((f' i).comp (meridian j))
      rw [hg']
      rfl
    · change (g (Fin.natAdd r i)).comp (parallel j) = l'.comp ((f' i).comp (parallel j))
      rw [hg']
      rfl
  let I := coverOffOf l (coreUnion f) (coreUnion g) h
  let I' := coverOffOf l' (coreUnion f') (coreUnion g) h'
  have s₁ : ∀ s, (sphereImage (liftOff (coreUnion g)
      (bg (Sum.map (Fin.castAdd r') (Fin.castAdd r') s)) (hgm _)) :
        Homology ℤ (Cover U (offMap ψ (coreUnion g))) j) =
      Homology.map ℤ I j (sphereImage (liftOff (coreUnion f) (bf s) (hfm s))) := by
    intro s
    rw [liftOff_comp_coverOffOf l (coreUnion f) (coreUnion g) h (bf s) (hfm s) _ (hgm _) (e₁ s),
      map_sphereImage]
  have s₂ : ∀ s, (sphereImage (liftOff (coreUnion g)
      (bg (Sum.map (Fin.natAdd r) (Fin.natAdd r) s)) (hgm _)) :
        Homology ℤ (Cover U (offMap ψ (coreUnion g))) j) =
      Homology.map ℤ I' j (sphereImage (liftOff (coreUnion f') (bf' s) (hfm' s))) := by
    intro s
    rw [liftOff_comp_coverOffOf l' (coreUnion f') (coreUnion g) h' (bf' s) (hfm' s) _ (hgm _)
      (e₂ s), map_sphereImage]
  have hsum : (∑ t, op (x t) • (sphereImage (liftOff (coreUnion g) (bg t) (hgm t)) :
        Homology ℤ (Cover U (offMap ψ (coreUnion g))) j)) =
      Homology.map ℤ I j (∑ s, op ((x ∘ Sum.map (Fin.castAdd r') (Fin.castAdd r')) s) •
        (sphereImage (liftOff (coreUnion f) (bf s) (hfm s)) :
          Homology ℤ (Cover U (offMap φ (coreUnion f))) j)) +
      Homology.map ℤ I' j (∑ s, op ((x ∘ Sum.map (Fin.natAdd r) (Fin.natAdd r)) s) •
        (sphereImage (liftOff (coreUnion f') (bf' s) (hfm' s)) :
          Homology ℤ (Cover U (offMap φ' (coreUnion f'))) j)) := by
    have split : ∀ F : Fin (r + r') ⊕ Fin (r + r') →
        Homology ℤ (Cover U (offMap ψ (coreUnion g))) j,
        ∑ t, F t = ∑ s, F (Sum.map (Fin.castAdd r') (Fin.castAdd r') s) +
          ∑ s, F (Sum.map (Fin.natAdd r) (Fin.natAdd r) s) := by
      intro F
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_add,
        Fin.sum_univ_add]
      exact add_add_add_comm _ _ _ _
    rw [split, map_sum, map_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun s _ => ?_) (Finset.sum_congr rfl fun s _ => ?_)
    · rw [s₁, map_op_smul_of_equivariant I (fun c z => coverOffOf_smul l hl _ _ h c z)]
      rfl
    · rw [s₂, map_op_smul_of_equivariant I' (fun c z => coverOffOf_smul l' hl' _ _ h' c z)]
      rfl
  rw [mem_relationsOff, mem_relationsOff, mem_relationsOff, hsum]
  constructor
  · intro hz
    have h0 : (0 : Homology ℤ (Cover U (offMap ψ (coreUnion g))) j) =
        Homology.map ℤ I j 0 + Homology.map ℤ I' j 0 := by
      rw [map_zero, map_zero, add_zero]
    exact Prod.ext_iff.1 (hbij.injective (a₁ := (_, _)) (a₂ := (0, 0)) (hz.trans h0))
  · rintro ⟨hz, hz'⟩
    rw [hz, hz', map_zero, map_zero, add_zero]

end Novikov.WallSurgery.Tori
