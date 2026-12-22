module

public import Novikov.StableHomeomorphism.End.Acyclic.Duality
public import Novikov.TopologicalBordism.NormalBundle
public import Novikov.SerreClass.Sphere.Grassmann
public import Novikov.SerreClass.Sphere.SphereHomology

@[expose] public section

noncomputable section

open Set Function Topology Metric OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.EndCollar

universe u

theorem finite_homology_of_compactManifold (d : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Fin d → ℝ) M] (n : ℕ) :
    Module.Finite ℤ (Homology ℤ M n) := by
  have : Small.{0} M := by
    have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℝ) M
    rcases isEmpty_or_nonempty M with hM | hM
    · infer_instance
    · exact Novikov.HomotopySphere.EvenSurgery.small_of_secondCountable M
  let S := Shrink.{0} M
  let : TopologicalSpace S := TopologicalSpace.induced (equivShrink M).symm inferInstance
  let g : S ≃ₜ M := (equivShrink M).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space S := g.symm.t2Space
  have : CompactSpace S := g.symm.compactSpace
  let := chartedSpaceOfHomeomorph (d := d) g
  obtain ⟨N, V, hV, i, ρ, hρ⟩ :=
    Novikov.isEuclideanNeighborhoodRetract_of_compactManifold d S
  have h := Novikov.Serre.hfg_of_compact_retract
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(V, Fin N → ℝ)).comp i) hV (fun x => (i x).2) ρ
    (fun x => hρ x) n
  rw [Novikov.Serre.hfg_iff_integralHomology] at h
  have h' : Module.Finite ℤ (integralHomology (TopCat.of S) n) := h
  have : Module.Finite ℤ (Homology ℤ S n) :=
    Module.Finite.equiv (HomotopySphere.OddSurgery.homologyEquiv S n)
  have hg : (g : C(S, M)).comp (g.symm : C(M, S)) = ContinuousMap.id M :=
    ContinuousMap.ext g.apply_symm_apply
  refine Module.Finite.of_surjective
    (Homology.map ℤ (g : C(S, M)) n).toAddMonoidHom.toIntLinearMap fun a =>
      ⟨Homology.map ℤ (g.symm : C(M, S)) n a, ?_⟩
  change Homology.map ℤ (g : C(S, M)) n (Homology.map ℤ (g.symm : C(M, S)) n a) = a
  rw [← LinearMap.comp_apply, ← Homology.map_comp, hg, Homology.map_id, LinearMap.id_apply]

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  (h : W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ)

include h

omit [ChartedSpace (Fin (m + 2) → ℝ) W] in
theorem subsingleton_homology_end (k : ℕ) (hk : k + 1 ≠ m + 1) :
    Subsingleton (Homology ℤ W (k + 1)) := by
  have : Subsingleton (Homology ℤ (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (k + 1)) :=
    Novikov.Serre.subsingleton_homology_sphere ℤ m k hk
  obtain ⟨contract⟩ := ContractibleSpace.hequiv_unit ℝ
  let e : ContinuousMap.HomotopyEquiv W (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    h.toHomotopyEquiv.trans (((ContinuousMap.HomotopyEquiv.refl _).prodCongr contract).trans
      (Homeomorph.prodPUnit _).toHomotopyEquiv)
  obtain ⟨H⟩ := e.left_inv
  refine subsingleton_of_forall_eq 0 fun a => ?_
  have h1 : Homology.map ℤ (e.invFun.comp e.toFun) (k + 1) a = a := by
    rw [Homology.map_eq_of_homotopic ℤ ⟨H⟩, Homology.map_id, LinearMap.id_apply]
  rw [← h1, Homology.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (Homology.map ℤ e.toFun (k + 1) a) 0, map_zero]

namespace Cut

variable (c : Cut m W)

theorem surjective_homology_toSide (k : ℕ) (hk : k + 1 ≠ m + 1) :
    Surjective (Homology.map ℤ c.toSide (k + 1)) := by
  have : T2Space W := h.symm.t2Space
  intro a
  obtain ⟨z, hz, rfl⟩ := (singularComplex ℤ c.side).exists_representative (k + 1) a
  obtain ⟨O, ρ, hO, hsub, hrangeO, hρ, -⟩ := c.exists_levelRetraction
  set P : Set W := interior c.side ∪ range c.map with hP
  set Q : Set W := c.sideᶜ ∪ range c.map with hQ
  have hPo : IsOpen P := isOpen_interior.union c.smooth.isOpenEmbedding.isOpen_range
  have hQo : IsOpen Q := c.isClosed.isOpen_compl.union c.smooth.isOpenEmbedding.isOpen_range
  have hlevel : c.level ⊆ range c.map := by
    rintro _ ⟨s, rfl⟩
    exact mem_range_self _
  have hsideP : c.side ⊆ P := fun x hx => by
    by_cases h' : x ∈ interior c.side
    · exact Or.inl h'
    · exact Or.inr (hlevel (c.mem_level hx h'))
  have hPQ : P ∪ Q = univ := eq_univ_of_forall fun x => by
    by_cases h' : x ∈ c.side
    · exact Or.inl (hsideP h')
    · exact Or.inr (Or.inl h')
  have hinter : P ∩ Q = range c.map := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ⟨Or.inr hx, Or.inr hx⟩
    rcases hx.1 with h1 | h1
    · exact hx.2.resolve_left fun h2 => h2 (interior_subset h1)
    · exact h1
  let val : C(c.side, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hzc : push ℤ val (k + 1) z ∈ (singularComplex ℤ W).cycles (k + 1) :=
    (inducedMap ℤ val).maps_cycles hz
  have hW : Subsingleton ((singularComplex ℤ W).Homology (k + 1)) :=
    subsingleton_homology_end h k hk
  obtain ⟨b, hb⟩ := ((singularComplex ℤ W).cycleClass_eq_zero_iff hzc).1 (Subsingleton.elim _ _)
  have hzP : push ℤ val (k + 1) z ∈ supportedIn ℤ P (k + 1) :=
    push_supportedIn ℤ val (fun x _ => hsideP x.2) _ (mem_supportedIn_univ z)
  obtain ⟨b', hb', e⟩ := homologous_in ℤ hPo hQo (x := push ℤ val (k + 1) z)
    (Submodule.mem_sup_left hzP) (y := b) (by rw [hPQ]; exact mem_supportedIn_univ b) hb.symm
  obtain ⟨bP, hbP, bQ, hbQ, rfl⟩ := Submodule.mem_sup.mp hb'
  rw [map_add] at e
  have hw : boundary ℤ (k + 1) bQ ∈ supportedIn ℤ (range c.map) (k + 1) := by
    have h1 : boundary ℤ (k + 1) bQ ∈ supportedIn ℤ P (k + 1) := by
      rw [show boundary ℤ (k + 1) bQ =
        push ℤ val (k + 1) z - boundary ℤ (k + 1) bP by rw [e, add_sub_cancel_left]]
      exact sub_mem hzP ((supportedComplex ℤ P).d_mem hbP)
    have h2 : boundary ℤ (k + 1) bQ ∈ supportedIn ℤ Q (k + 1) := (supportedComplex ℤ Q).d_mem hbQ
    rw [← hinter, show supportedIn ℤ (P ∩ Q) (k + 1) =
      (supportedComplex ℤ (P ∩ Q)).chains (k + 1) from rfl, supportedComplex_inter]
    exact ⟨h1, h2⟩
  let f : C(c.S × ℝ, W) := ⟨c.map, c.smooth.isOpenEmbedding.continuous⟩
  have hf : IsInducing f := c.smooth.isOpenEmbedding.isInducing
  have hw' : boundary ℤ (k + 1) bQ ∈ (supportedIn ℤ (univ : Set (c.S × ℝ)) (k + 1)).map
      (push ℤ f (k + 1)) := by
    rwa [map_supportedIn ℤ f (n := k + 1) hf, image_univ]
  obtain ⟨v, -, hv⟩ := hw'
  have hvc : v ∈ (singularComplex ℤ (c.S × ℝ)).cycles (k + 1) := by
    refine injective_push ℤ f c.smooth.isOpenEmbedding.injective k ?_
    change push ℤ f k (boundary ℤ k v) = push ℤ f k 0
    rw [push_boundary, hv, map_zero]
    exact (singularComplex ℤ W).d_sq k bQ
  let pr : C(c.S × ℝ, c.S) := ContinuousMap.fst
  let ι : C(c.S, c.S × ℝ) := ⟨fun s => (s, 0), continuous_id.prodMk continuous_const⟩
  have hhom : (ι.comp pr).Homotopic (ContinuousMap.id (c.S × ℝ)) :=
    ⟨{ toFun := fun q => (q.2.1, (q.1 : ℝ) * q.2.2)
       continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
         ((continuous_subtype_val.comp continuous_fst).mul (continuous_snd.comp continuous_snd))
       map_zero_left := fun p => Prod.ext rfl (zero_mul p.2)
       map_one_left := fun p => Prod.ext rfl (one_mul p.2) }⟩
  set s := push ℤ pr (k + 1) v with hs
  have hsc : s ∈ (singularComplex ℤ c.S).cycles (k + 1) :=
    (inducedMap ℤ pr).maps_cycles hvc
  have hιs : push ℤ ι (k + 1) s ∈ (singularComplex ℤ (c.S × ℝ)).cycles (k + 1) :=
    (inducedMap ℤ ι).maps_cycles hsc
  have hclass : (singularComplex ℤ (c.S × ℝ)).cycleClass _ hιs =
      (singularComplex ℤ (c.S × ℝ)).cycleClass v hvc := by
    have h1 := LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ hhom (k + 1))
      ((singularComplex ℤ (c.S × ℝ)).cycleClass v hvc)
    rw [Homology.map_id, LinearMap.id_apply, Homology.map_comp, LinearMap.comp_apply] at h1
    refine Eq.trans ?_ h1
    exact ((congrArg (Homology.map ℤ ι (k + 1))
      ((inducedMap ℤ pr).homologyMap_cycleClass hvc)).trans
        ((inducedMap ℤ ι).homologyMap_cycleClass hsc)).symm
  obtain ⟨d, hd⟩ := ((singularComplex ℤ (c.S × ℝ)).cycleClass_eq_iff hvc hιs).1 hclass.symm
  replace hd : boundary ℤ (k + 1) d = v - push ℤ ι (k + 1) s := hd
  let j : C(O, W) := ⟨Subtype.val, continuous_subtype_val⟩
  let i : C(c.side, O) := ⟨fun x => ⟨x.1, hsub x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hi : ρ.comp i = ContinuousMap.id c.side :=
    ContinuousMap.ext fun x => Subtype.ext (hρ (i x) x.2)
  let kk : C(c.S, O) := ⟨fun s => ⟨c.map (s, 0), hrangeO (mem_range_self _)⟩,
    c.continuous_level.subtype_mk _⟩
  have hkk : ρ.comp kk = c.toSide :=
    ContinuousMap.ext fun s => Subtype.ext (hρ (kk s) ((c.mem_side s 0).2 le_rfl))
  have hPO : P ⊆ O := union_subset (interior_subset.trans hsub) hrangeO
  have hb0 : bP + push ℤ f (k + 2) d ∈ supportedIn ℤ O (k + 2) :=
    add_mem (supportedComplex_mono hPO _ hbP) (push_supportedIn ℤ f
      (fun x _ => hrangeO (mem_range_self x)) _ (mem_supportedIn_univ d))
  have hb1 : bP + push ℤ f (k + 2) d ∈ (supportedIn ℤ (univ : Set O) (k + 2)).map
      (push ℤ j (k + 2)) := by
    rw [map_supportedIn ℤ j (n := k + 2) IsInducing.subtypeVal, image_univ,
      show range j = O from Subtype.range_coe]
    exact hb0
  obtain ⟨t, -, ht⟩ := hb1
  have hks : push ℤ kk (k + 1) s ∈ (singularComplex ℤ O).cycles (k + 1) :=
    (inducedMap ℤ kk).maps_cycles hsc
  have hiz : push ℤ i (k + 1) z ∈ (singularComplex ℤ O).cycles (k + 1) :=
    (inducedMap ℤ i).maps_cycles hz
  have hO' : (singularComplex ℤ O).cycleClass _ hiz = (singularComplex ℤ O).cycleClass _ hks := by
    refine ((singularComplex ℤ O).cycleClass_eq_iff hiz hks).2 ⟨t, ?_⟩
    change boundary ℤ (k + 1) t = push ℤ i (k + 1) z - push ℤ kk (k + 1) s
    refine injective_push ℤ j Subtype.val_injective (k + 1) ?_
    have h1 : push ℤ j (k + 1) (push ℤ i (k + 1) z) = push ℤ val (k + 1) z := push_comp ..
    have h2 : push ℤ j (k + 1) (push ℤ kk (k + 1) s) =
        push ℤ f (k + 1) (push ℤ ι (k + 1) s) :=
      (push_comp ℤ kk j (k + 1) s).trans (push_comp ℤ ι f (k + 1) s).symm
    have h3 : boundary ℤ (k + 1) (push ℤ f (k + 2) d) =
        push ℤ f (k + 1) v - push ℤ f (k + 1) (push ℤ ι (k + 1) s) :=
      (push_boundary ℤ f (k + 1) d).symm.trans
        ((congrArg (push ℤ f (k + 1)) hd).trans (map_sub _ _ _))
    rw [push_boundary, ht, map_add, map_sub, h1, h2, h3, hv, e]
    abel
  refine ⟨(singularComplex ℤ c.S).cycleClass s hsc, ?_⟩
  have h1 : Homology.map ℤ ρ (k + 1) ((singularComplex ℤ O).cycleClass _ hks) =
      Homology.map ℤ c.toSide (k + 1) ((singularComplex ℤ c.S).cycleClass s hsc) := by
    rw [← hkk, Homology.map_comp, LinearMap.comp_apply]
    exact congrArg _ ((inducedMap ℤ kk).homologyMap_cycleClass hsc).symm
  have h2 : Homology.map ℤ ρ (k + 1) ((singularComplex ℤ O).cycleClass _ hiz) =
      (singularComplex ℤ c.side).cycleClass z hz := by
    have h3 : Homology.map ℤ ρ (k + 1) (Homology.map ℤ i (k + 1)
        ((singularComplex ℤ c.side).cycleClass z hz)) =
          (singularComplex ℤ c.side).cycleClass z hz := by
      rw [← LinearMap.comp_apply, ← Homology.map_comp, hi, Homology.map_id, LinearMap.id_apply]
    refine Eq.trans (congrArg _ ?_) h3
    exact ((inducedMap ℤ i).homologyMap_cycleClass hz).symm
  rw [← h1, ← hO', h2]

theorem finite_relative_homology (hm : 2 ≤ m) :
    Module.Finite ℤ ((Relative.complex ℤ c.sideLevel).Homology m) := by
  have : T2Space W := h.symm.t2Space
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have : Module.Finite ℤ (Homology ℤ c.S (k + 2)) :=
    finite_homology_of_compactManifold (k + 2 + 1) c.S _
  have : Module.Finite ℤ (Homology ℤ c.S (k + 1)) :=
    finite_homology_of_compactManifold (k + 2 + 1) c.S _
  have : Module.Finite ℤ ((singularComplex ℤ c.side).Homology (k + 2)) :=
    Module.Finite.of_surjective (Homology.map ℤ c.toSide (k + 2)).toAddMonoidHom.toIntLinearMap
      (c.surjective_homology_toSide h (k + 1) (by omega))
  have : Module.Finite ℤ ((supportedComplex ℤ c.sideLevel).complex.Homology (k + 1)) := by
    have : Module.Finite ℤ (Homology ℤ c.sideLevel (k + 1)) := by
      set g := c.levelHomeomorph
      have hg : (g : C(c.S, c.sideLevel)).comp (g.symm : C(c.sideLevel, c.S)) =
          ContinuousMap.id c.sideLevel := ContinuousMap.ext g.apply_symm_apply
      refine Module.Finite.of_surjective
        (Homology.map ℤ (g : C(c.S, c.sideLevel)) (k + 1)).toAddMonoidHom.toIntLinearMap fun a =>
          ⟨Homology.map ℤ (g.symm : C(c.sideLevel, c.S)) (k + 1) a, ?_⟩
      change Homology.map ℤ (g : C(c.S, c.sideLevel)) (k + 1)
        (Homology.map ℤ (g.symm : C(c.sideLevel, c.S)) (k + 1) a) = a
      rw [← LinearMap.comp_apply, ← Homology.map_comp, hg, Homology.map_id, LinearMap.id_apply]
    exact Module.Finite.equiv
      (Relative.subspaceEquiv ℤ c.sideLevel (k + 1)).toAddEquiv.toIntLinearEquiv
  have hex := (supportedComplex ℤ c.sideLevel).shortExact.exact_right (k + 1)
  set δ := ((supportedComplex ℤ c.sideLevel).shortExact.connecting
    (k + 1)).toAddMonoidHom.toIntLinearMap with hδ
  set p := ((supportedComplex ℤ c.sideLevel).projection.homologyMap
    (k + 1 + 1)).toAddMonoidHom.toIntLinearMap with hp
  have hker : LinearMap.ker δ = LinearMap.range p := by
    ext x
    exact hex x
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker δ (IsNoetherian.noetherian _) ?_⟩
  rw [top_inf_eq, hker, ← Submodule.map_top]
  exact Module.Finite.fg_top.map _

end Cut

end Novikov.EndCollar
