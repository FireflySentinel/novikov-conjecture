module

public import Novikov.Microbundle.HomotopyTheorem

@[expose] public section

noncomputable section

open Set Topology Filter

namespace Novikov.TopologicalMicrobundle

universe u v w

variable {n : ℕ} {X : Type u} {E : Type v} {B : Type w} {E' : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E']
    {γ : TopologicalMicrobundle B E' (Fin n → ℝ)} {F : C(unitInterval × X, B)}

theorem exists_constantIsomorphism (S : Set X) (hF : ∀ t, ∀ x ∈ S, F (t, x) = F (0, x)) :
    ∃ f' : MicroIsomorphism ((γ.comap F).restrict (univ ×ˢ S))
        (((γ.comap F).comap (zeroSlice X)).cylinder.restrict (univ ×ˢ S)),
      (∀ z ∈ f'.map.source, ∀ (x : X) (h : (γ.comap F).projection z.1 = (0, x)),
        (f'.map z).1 = (0, ⟨(x, z.1), h.symm⟩)) ∧
      ∀ z, z ∈ f'.map.source ∧ (f'.map z).1.1 = z.1.1.1.1 ∧
        (f'.map z).1.2.1.2.1 = ((0, z.1.1.1.2), z.1.1.2) := by
  let Z := {y : (unitInterval × X) × E' // F y.1 = γ.projection y.2}
  let Z₀ := {w : X × Z // zeroSlice X w.1 = (γ.comap F).projection w.2}
  have hmem : ∀ z : (γ.comap F).projection ⁻¹' (univ ×ˢ S), z.1.1.1.2 ∈ S := fun z => z.2.2
  have h₀ : ∀ z : (γ.comap F).projection ⁻¹' (univ ×ˢ S),
      F (0, z.1.1.1.2) = γ.projection z.1.1.2 := fun z =>
    (hF z.1.1.1.1 _ (hmem z)).symm.trans z.1.2
  let y : (γ.comap F).projection ⁻¹' (univ ×ˢ S) → unitInterval × Z₀ := fun z =>
    (z.1.1.1.1, ⟨(z.1.1.1.2, ⟨((0, z.1.1.1.2), z.1.1.2), h₀ z⟩), rfl⟩)
  have hyc : Continuous y := by
    have hz : Continuous fun z : (γ.comap F).projection ⁻¹' (univ ×ˢ S) => z.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    refine (continuous_fst.comp (continuous_fst.comp hz)).prodMk (Continuous.subtype_mk ?_ _)
    exact (continuous_snd.comp (continuous_fst.comp hz)).prodMk
      (((continuous_const.prodMk (continuous_snd.comp (continuous_fst.comp hz))).prodMk
        (continuous_snd.comp hz)).subtype_mk _)
  have hys : ∀ z, (((γ.comap F).comap (zeroSlice X)).cylinder.projection (y z)) ∈ univ ×ˢ S :=
    fun z => ⟨mem_univ _, hmem z⟩
  have h₁ : ∀ w : (((γ.comap F).comap (zeroSlice X)).cylinder.projection ⁻¹' (univ ×ˢ S)),
      F (w.1.1, w.1.2.1.1) = γ.projection w.1.2.1.2.1.2 := by
    intro w
    have hS : w.1.2.1.1 ∈ S := w.2.2
    have h := congrArg Prod.snd w.1.2.2
    have h' := congrArg Prod.fst w.1.2.2
    refine (hF w.1.1 _ hS).trans (Eq.trans ?_ w.1.2.1.2.2)
    exact congrArg F (Prod.ext h' h)
  let y' : (((γ.comap F).comap (zeroSlice X)).cylinder.projection ⁻¹' (univ ×ˢ S)) → Z := fun w =>
    ⟨((w.1.1, w.1.2.1.1), w.1.2.1.2.1.2), h₁ w⟩
  have hy'c : Continuous y' := by
    have hw : Continuous fun w : (((γ.comap F).comap (zeroSlice X)).cylinder.projection ⁻¹'
        (univ ×ˢ S)) => w.1.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    refine Continuous.subtype_mk (((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_fst.comp hw)).prodMk ?_) _
    exact continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp hw))
  have hy's : ∀ w, (γ.comap F).projection (y' w) ∈ univ ×ˢ S := fun w => ⟨mem_univ _, w.2.2⟩
  let e : (γ.comap F).projection ⁻¹' (univ ×ˢ S) ≃ₜ
      (((γ.comap F).comap (zeroSlice X)).cylinder.projection ⁻¹' (univ ×ˢ S)) :=
    { toFun := fun z => ⟨y z, hys z⟩
      invFun := fun w => ⟨y' w, hy's w⟩
      left_inv := fun z => rfl
      right_inv := fun w => by
        rcases w with ⟨⟨t, ⟨⟨x, ⟨⟨⟨s, x'⟩, e⟩, he⟩⟩, hw⟩⟩, hS⟩
        obtain ⟨hs, hx⟩ := Prod.mk.inj hw
        change (0 : unitInterval) = s at hs
        change x = x' at hx
        subst hs hx
        rfl
      continuous_toFun := hyc.subtype_mk _
      continuous_invFun := hy'c.subtype_mk _ }
  refine ⟨⟨e.toOpenPartialHomeomorph, fun _ => mem_univ _, fun a => ?_, fun z _ => rfl⟩,
    fun z _ x h => ?_, fun z => ⟨mem_univ _, rfl, rfl⟩⟩
  · rcases a with ⟨⟨t, x⟩, ha⟩
    refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_)))))
    exact congrArg γ.sectionMap (hF t x ha.2)
  · change (y z) = _
    rcases z with ⟨⟨⟨⟨t, x'⟩, e⟩, he⟩, hS⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

theorem exists_microbundleMap_cylinder (ξ : TopologicalMicrobundle X E (Fin n → ℝ))
    {φ : C(X, B)} (f : MicrobundleMap ξ γ φ) (hF₀ : ∀ x, F (0, x) = φ x)
    (Φ : MicroIsomorphism (γ.comap F) ((γ.comap F).comap (zeroSlice X)).cylinder)
    (hΦ : ∀ z ∈ Φ.map.source, ∀ (x : X) (h : (γ.comap F).projection z = (0, x)),
      Φ.map z = (0, ⟨(x, z), h.symm⟩)) :
    ∃ G : MicrobundleMap ξ.cylinder γ F,
      (∃ W : Set E, IsOpen W ∧ range ξ.sectionMap ⊆ W ∧ W ⊆ f.domain ∧
        ∀ z ∈ W, (0, z) ∈ G.domain ∧ G.toFun (0, z) = f.toFun z) ∧
      ∀ (t : unitInterval) (z : E), z ∈ f.domain →
        ∀ y : {y : (unitInterval × X) × E' // F y.1 = γ.projection y.2},
          y.1 = ((t, ξ.projection z), f.toFun z) → y ∈ Φ.map.source →
          (∀ w, (Φ.map y).2.1.2 = w → w.1 = ((0, ξ.projection z), f.toFun z)) →
          (t, z) ∈ G.domain ∧ G.toFun (t, z) = f.toFun z := by
  classical
  let Z := {y : (unitInterval × X) × E' // F y.1 = γ.projection y.2}
  let Z₀ := {w : X × Z // zeroSlice X w.1 = (γ.comap F).projection w.2}
  have hfp : ∀ z ∈ f.domain, F (0, ξ.projection z) = γ.projection (f.toFun z) := fun z hz =>
    (hF₀ _).trans (f.projection_eq z hz).symm
  let pt : unitInterval × f.domain → unitInterval × Z₀ := fun w =>
    (w.1, ⟨(ξ.projection w.2.1, ⟨((0, ξ.projection w.2.1), f.toFun w.2.1), hfp _ w.2.2⟩), rfl⟩)
  have hfc : Continuous fun w : unitInterval × f.domain => f.toFun w.2.1 :=
    f.continuousOn.domRestrict.comp continuous_snd
  have hxc : Continuous fun w : unitInterval × f.domain => ξ.projection w.2.1 :=
    ξ.projection.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hpt : Continuous pt :=
    continuous_fst.prodMk ((hxc.prodMk (((continuous_const.prodMk hxc).prodMk hfc).subtype_mk
      _)).subtype_mk _)
  let H : unitInterval × E → E' := fun w =>
    if h : w.2 ∈ f.domain then (Φ.map.symm (pt (w.1, ⟨w.2, h⟩))).1.2 else f.toFun w.2
  let D : Set (unitInterval × E) := {w | ∃ h : w.2 ∈ f.domain, pt (w.1, ⟨w.2, h⟩) ∈ Φ.map.target}
  have hH : ∀ w (h : w.2 ∈ f.domain), H w = (Φ.map.symm (pt (w.1, ⟨w.2, h⟩))).1.2 :=
    fun w h => dite_eq_left h
  let D₀ : Set (unitInterval × f.domain) := pt ⁻¹' Φ.map.target
  have hD₀ : IsOpen D₀ := Φ.map.open_target.preimage hpt
  let j : unitInterval × f.domain → unitInterval × E := Prod.map id Subtype.val
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.id.prodMap f.isOpen_domain.isOpenEmbedding_subtypeVal
  have hDj : D = j '' D₀ := by
    ext w
    constructor
    · rintro ⟨h, hw⟩; exact ⟨(w.1, ⟨w.2, h⟩), hw, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v.2.2, hv⟩
  have hD : IsOpen D := hDj ▸ hj.isOpenMap _ hD₀
  have hHc : ContinuousOn H D := by
    rw [hDj, hj.isInducing.continuousOn_image_iff]
    refine ContinuousOn.congr ?_ (g := H ∘ j) (f := fun v => (Φ.map.symm (pt v)).1.2)
      fun v _ => hH (j v) v.2.2
    exact (continuous_snd.comp continuous_subtype_val).comp_continuousOn
      (Φ.map.continuousOn_symm.comp hpt.continuousOn fun _ h => h)
  have hsymm : ∀ w ∈ Φ.map.target, (γ.comap F).projection (Φ.map.symm w) =
      (w.1, w.2.1.1) := by
    intro w hw
    have h := Φ.projection_eq _ (Φ.map.map_target hw)
    rw [Φ.map.right_inv hw] at h
    exact h.symm
  have hHp : ∀ w ∈ D, γ.projection (H w) = F (w.1, ξ.projection w.2) := by
    rintro w ⟨h, hw⟩
    rw [hH w h, ← (Φ.map.symm (pt (w.1, ⟨w.2, h⟩))).2]
    exact congrArg F (hsymm _ hw)
  have hsec : ∀ (t : unitInterval) (x : X), (t, ξ.sectionMap x) ∈ D ∧
      H (t, ξ.sectionMap x) = γ.sectionMap (F (t, x)) := by
    intro t x
    have h := f.section_mem x
    have hpx : ξ.projection (ξ.sectionMap x) = x := ξ.projection_section x
    have e : pt (t, ⟨ξ.sectionMap x, h⟩) = Φ.map ((γ.comap F).sectionMap (t, x)) := by
      rw [Φ.section_eq]
      refine Prod.ext rfl (Subtype.ext (Prod.ext hpx (Subtype.ext (Prod.ext
        (Prod.ext rfl hpx) ?_))))
      change f.toFun (ξ.sectionMap x) = γ.sectionMap (F (0, x))
      rw [f.section_eq, hF₀]
    have hm := Φ.section_mem (t, x)
    refine ⟨⟨h, e ▸ Φ.map.map_source hm⟩, ?_⟩
    rw [hH (t, ξ.sectionMap x) h]
    exact congrArg (fun q : Z => q.1.2) ((congrArg Φ.map.symm e).trans (Φ.map.left_inv hm))
  let G : MicrobundleMap ξ.cylinder γ F :=
    { domain := D
      isOpen_domain := hD
      section_mem := fun a => (hsec a.1 a.2).1
      toFun := H
      continuousOn := hHc
      section_eq := fun a => (hsec a.1 a.2).2
      projection_eq := hHp
      isOpenEmbedding_fiber := by
        rintro ⟨t, x⟩
        let K := {w : unitInterval × Z₀ //
          ((γ.comap F).comap (zeroSlice X)).cylinder.projection w = (t, x)}
        let Zf := {y : Z // (γ.comap F).projection y = (t, x)}
        let Ff := {z : f.domain // ξ.projection z.1 = x}
        have hpx : ∀ w : {w : D // ξ.cylinder.projection w.1 = (t, x)},
            w.1.1.1 = t ∧ ξ.projection w.1.1.2 = x := fun w =>
          Prod.mk.inj w.2
        let j₁ : {w : D // ξ.cylinder.projection w.1 = (t, x)} → Ff := fun w =>
          ⟨⟨w.1.1.2, w.1.2.1⟩, (hpx w).2⟩
        have hj₁ : IsOpenEmbedding j₁ := by
          let O : Set Ff := {z | pt (t, z.1) ∈ Φ.map.target}
          have hO : IsOpen O := Φ.map.open_target.preimage
            (hpt.comp (continuous_const.prodMk continuous_subtype_val))
          have hmem : ∀ w : {w : D // ξ.cylinder.projection w.1 = (t, x)}, j₁ w ∈ O := by
            intro w
            obtain ⟨h, hw⟩ := w.1.2
            exact Eq.subst (motive := fun s => pt (s, ⟨w.1.1.2, h⟩) ∈ Φ.map.target)
              (hpx w).1 hw
          let e : {w : D // ξ.cylinder.projection w.1 = (t, x)} ≃ₜ O :=
            { toFun := fun w => ⟨j₁ w, hmem w⟩
              invFun := fun z => ⟨⟨(t, z.1.1.1), z.1.1.2, z.2⟩, Prod.ext rfl z.1.2⟩
              left_inv := fun w =>
                Subtype.ext (Subtype.ext (Prod.ext (hpx w).1.symm rfl))
              right_inv := fun _ => rfl
              continuous_toFun := by
                refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
                  ?_ _) _) _
                exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
              continuous_invFun := by
                refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.prodMk
                  ?_) _) _
                exact continuous_subtype_val.comp
                  (continuous_subtype_val.comp continuous_subtype_val) }
          exact hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
        let Gf := {e : E' // γ.projection e = φ x}
        have hGf : ∀ e : Gf, F (0, x) = γ.projection e.1 := fun e => (hF₀ x).trans e.2.symm
        have hK : ∀ w : K, w.1.1 = t ∧ w.1.2.1.1 = x := fun w => Prod.mk.inj w.2
        have hK₀ : ∀ w : K, w.1.2.1.2.1.1 = (0, x) := fun w =>
          w.1.2.2.symm.trans (congrArg (fun v => ((0 : unitInterval), v)) (hK w).2)
        have hK₁ : ∀ w : K, γ.projection w.1.2.1.2.1.2 = φ x := fun w => by
          rw [← w.1.2.1.2.2, hK₀ w, hF₀]
        let a : Gf ≃ₜ K :=
          { toFun := fun e => ⟨(t, ⟨(x, ⟨((0, x), e.1), hGf e⟩), rfl⟩), rfl⟩
            invFun := fun w => ⟨w.1.2.1.2.1.2, hK₁ w⟩
            left_inv := fun _ => rfl
            right_inv := fun w => by
              refine Subtype.ext (Prod.ext (hK w).1.symm (Subtype.ext (Prod.ext (hK w).2.symm
                (Subtype.ext (Prod.ext (hK₀ w).symm rfl)))))
            continuous_toFun := by
              refine Continuous.subtype_mk (continuous_const.prodMk (Continuous.subtype_mk
                (continuous_const.prodMk (Continuous.subtype_mk (continuous_const.prodMk
                  continuous_subtype_val) _)) _)) _
            continuous_invFun := by
              refine Continuous.subtype_mk ?_ _
              exact continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp
                (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))) }
        have hZ : ∀ y : Zf, F (t, x) = γ.projection y.1.1.2 := fun y => by
          rw [← y.1.2]; exact congrArg F y.2.symm
        let c : Zf ≃ₜ {e : E' // γ.projection e = F (t, x)} :=
          { toFun := fun y => ⟨y.1.1.2, (hZ y).symm⟩
            invFun := fun e => ⟨⟨((t, x), e.1), e.2.symm⟩, rfl⟩
            left_inv := fun y => Subtype.ext (Subtype.ext (Prod.ext y.2.symm rfl))
            right_inv := fun _ => rfl
            continuous_toFun := Continuous.subtype_mk (continuous_snd.comp
              (continuous_subtype_val.comp continuous_subtype_val)) _
            continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
              (continuous_const.prodMk continuous_subtype_val) _) _ }
        let T : Set K := {w | w.1 ∈ Φ.map.target}
        let T' : Set Zf := {y | y.1 ∈ Φ.map.source}
        have hT : IsOpen T := Φ.map.open_target.preimage continuous_subtype_val
        have hT' : IsOpen T' := Φ.map.open_source.preimage continuous_subtype_val
        have hback : ∀ w : T, (γ.comap F).projection (Φ.map.symm w.1.1) = (t, x) := fun w =>
          (hsymm _ w.2).trans w.1.2
        have hforth : ∀ y : T', ((γ.comap F).comap (zeroSlice X)).cylinder.projection
            (Φ.map y.1.1) = (t, x) := fun y => (Φ.projection_eq _ y.2).trans y.1.2
        let b : T ≃ₜ T' :=
          { toFun := fun w => ⟨⟨Φ.map.symm w.1.1, hback w⟩, Φ.map.map_target w.2⟩
            invFun := fun y => ⟨⟨Φ.map y.1.1, hforth y⟩, Φ.map.map_source y.2⟩
            left_inv := fun w => Subtype.ext (Subtype.ext (Φ.map.right_inv w.2))
            right_inv := fun y => Subtype.ext (Subtype.ext (Φ.map.left_inv y.2))
            continuous_toFun := by
              refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
              exact Φ.map.continuousOn_symm.comp_continuous
                (continuous_subtype_val.comp continuous_subtype_val) fun w => w.2
            continuous_invFun := by
              refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
              exact Φ.map.continuousOn.comp_continuous
                (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2 }
        let m : Ff → Gf := fun z =>
          ⟨f.toFun z.1, (f.projection_eq _ z.1.2).trans (congrArg φ z.2)⟩
        have haj : IsOpenEmbedding (a ∘ m ∘ j₁) :=
          a.isOpenEmbedding.comp ((f.isOpenEmbedding_fiber x).comp hj₁)
        have hmem : ∀ w, a (m (j₁ w)) ∈ T := by
          intro w
          obtain ⟨h, hw⟩ := w.1.2
          have e : (a (m (j₁ w))).1 = pt (w.1.1.1, ⟨w.1.1.2, h⟩) :=
            Prod.ext (hpx w).1.symm (Subtype.ext (Prod.ext (hpx w).2.symm
              (Subtype.ext (Prod.ext (Prod.ext rfl (hpx w).2.symm) rfl))))
          change (a (m (j₁ w))).1 ∈ Φ.map.target
          rw [e]; exact hw
        let k : {w : D // ξ.cylinder.projection w.1 = (t, x)} → T :=
          fun w => ⟨a (m (j₁ w)), hmem w⟩
        have hk : IsOpenEmbedding k :=
          (IsOpenEmbedding.of_comp_iff k hT.isOpenEmbedding_subtypeVal).mp haj
        have hall := c.isOpenEmbedding.comp (hT'.isOpenEmbedding_subtypeVal.comp
          (b.isOpenEmbedding.comp hk))
        refine Eq.subst (motive := IsOpenEmbedding) (funext fun w => ?_) hall
        obtain ⟨h, hw⟩ := w.1.2
        have e : (a (m (j₁ w))).1 = pt (w.1.1.1, ⟨w.1.1.2, h⟩) :=
          Prod.ext (hpx w).1.symm (Subtype.ext (Prod.ext (hpx w).2.symm
            (Subtype.ext (Prod.ext (Prod.ext rfl (hpx w).2.symm) rfl))))
        refine Subtype.ext ?_
        change (Φ.map.symm (a (m (j₁ w))).1).1.2 = H w.1.1
        rw [hH _ h, e] }
  have huse : ∀ (t : unitInterval) (z : E) (hz : z ∈ f.domain) (y : Z),
      y.1 = ((t, ξ.projection z), f.toFun z) → y ∈ Φ.map.source →
      (∀ w, (Φ.map y).2.1.2 = w → w.1 = ((0, ξ.projection z), f.toFun z)) →
      (t, z) ∈ G.domain ∧ G.toFun (t, z) = f.toFun z := by
    intro t z hz y hy hys hw
    have hyp : (γ.comap F).projection y = (t, ξ.projection z) := congrArg Prod.fst hy
    have hpr := Φ.projection_eq y hys
    rw [hyp] at hpr
    have h₁ : (Φ.map y).1 = t := congrArg Prod.fst hpr
    have h₂ : (Φ.map y).2.1.1 = ξ.projection z := congrArg Prod.snd hpr
    have e : Φ.map y = pt (t, ⟨z, hz⟩) :=
      Prod.ext h₁ (Subtype.ext (Prod.ext h₂ (Subtype.ext (hw _ rfl))))
    refine ⟨⟨hz, e ▸ Φ.map.map_source hys⟩, ?_⟩
    change H (t, z) = f.toFun z
    rw [hH (t, z) hz]
    change (Φ.map.symm (pt (t, ⟨z, hz⟩))).1.2 = f.toFun z
    rw [← e, Φ.map.left_inv hys, hy]
  refine ⟨G, ?_, huse⟩
  let y₀ : f.domain → Z := fun z => ⟨((0, ξ.projection z.1), f.toFun z.1), hfp _ z.2⟩
  have hy₀ : Continuous y₀ :=
    (((continuous_const.prodMk (ξ.projection.continuous.comp continuous_subtype_val)).prodMk
      f.continuousOn.domRestrict)).subtype_mk _
  refine ⟨Subtype.val '' (y₀ ⁻¹' Φ.map.source),
    f.isOpen_domain.isOpenMap_subtype_val _ (Φ.map.open_source.preimage hy₀), ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨⟨ξ.sectionMap x, f.section_mem x⟩, ?_, rfl⟩
    have e : y₀ ⟨ξ.sectionMap x, f.section_mem x⟩ = (γ.comap F).sectionMap (0, x) := by
      have hpx : ξ.projection (ξ.sectionMap x) = x := ξ.projection_section x
      refine Subtype.ext (Prod.ext (Prod.ext rfl hpx) ?_)
      change f.toFun (ξ.sectionMap x) = γ.sectionMap (F (0, x))
      rw [f.section_eq, hF₀]
    rw [mem_preimage, e]
    exact Φ.section_mem _
  · rintro _ ⟨z, -, rfl⟩; exact z.2
  · rintro _ ⟨z, hz, rfl⟩
    refine huse 0 z.1 z.2 (y₀ z) rfl hz fun w hw => ?_
    have e := hΦ (y₀ z) hz (ξ.projection z.1) rfl
    rw [← hw, e]

end Novikov.TopologicalMicrobundle

namespace Novikov

open TopologicalMicrobundle

universe u v w

theorem microbundleMap_homotopy_relative {n : ℕ} {X : Type u} {E : Type v} {B : Type w}
    {E' : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace E']
    (ξ : TopologicalMicrobundle X E (Fin n → ℝ)) (γ : TopologicalMicrobundle B E' (Fin n → ℝ))
    {φ : C(X, B)} (f : MicrobundleMap ξ γ φ) (F : C(unitInterval × X, B))
    (hF₀ : ∀ x, F (0, x) = φ x) {C N : Set X} (hC : IsClosed C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hF : ∀ t, ∀ x ∈ N, F (t, x) = φ x) :
    ∃ G : MicrobundleMap ξ.cylinder γ F,
      (∃ W : Set E, IsOpen W ∧ range ξ.sectionMap ⊆ W ∧ W ⊆ f.domain ∧
        ∀ z ∈ W, (0, z) ∈ G.domain ∧ G.toFun (0, z) = f.toFun z) ∧
      ∃ W : Set E, IsOpen W ∧ ξ.sectionMap '' C ⊆ W ∧ W ⊆ f.domain ∧
        ∀ t, ∀ z ∈ W, (t, z) ∈ G.domain ∧ G.toFun (t, z) = f.toFun z := by
  have hF' : ∀ t, ∀ x ∈ N, F (t, x) = F (0, x) := fun t x hx =>
    (hF t x hx).trans (hF₀ x).symm
  obtain ⟨f', hf', hfv⟩ := exists_constantIsomorphism (γ := γ) (F := F) N hF'
  obtain ⟨Φ, hΦ, W₀, hW₀, hW₀s, hW₀Φ, hW₀f⟩ :=
    microbundle_homotopy_relative (γ.comap F) hC hN hCN f' hf'
  obtain ⟨G, hG₀, hG⟩ := exists_microbundleMap_cylinder ξ f hF₀ Φ hΦ
  refine ⟨G, hG₀, ?_⟩
  let D : Set E := f.domain ∩ ξ.projection ⁻¹' N
  have hD : IsOpen D := f.isOpen_domain.inter (hN.preimage ξ.projection.continuous)
  have hp : ∀ t (z : D), F (t, ξ.projection z.1) = γ.projection (f.toFun z.1) := fun t z =>
    (hF t _ z.2.2).trans (f.projection_eq _ z.2.1).symm
  let y : unitInterval × D → {y : (unitInterval × X) × E' // F y.1 = γ.projection y.2} :=
    fun w => ⟨((w.1, ξ.projection w.2.1), f.toFun w.2.1), hp w.1 w.2⟩
  have hy : Continuous y := by
    refine Continuous.subtype_mk ((continuous_fst.prodMk (ξ.projection.continuous.comp
      (continuous_subtype_val.comp continuous_snd))).prodMk ?_) _
    exact (f.continuousOn.mono inter_subset_left).domRestrict.comp continuous_snd
  let O : Set D := {z | ∀ t, y (t, z) ∈ W₀}
  have hO : IsOpen O := by
    have hcl : IsClosed (Prod.snd '' (y ⁻¹' W₀)ᶜ : Set D) :=
      isClosedMap_snd_of_compactSpace _ (hW₀.preimage hy).isClosed_compl
    have e : O = (Prod.snd '' (y ⁻¹' W₀)ᶜ)ᶜ := by
      ext z
      constructor
      · rintro hz ⟨⟨t, z'⟩, hn, rfl⟩; exact hn (hz t)
      · intro hz t
        by_contra hn
        exact hz ⟨(t, z), hn, rfl⟩
    exact e ▸ hcl.isOpen_compl
  refine ⟨Subtype.val '' O, hD.isOpenMap_subtype_val _ hO, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hpx : ξ.projection (ξ.sectionMap x) = x := ξ.projection_section x
    have hxD : ξ.sectionMap x ∈ D :=
      ⟨f.section_mem x, by rw [mem_preimage, hpx]; exact hCN hx⟩
    refine ⟨⟨_, hxD⟩, fun t => ?_, rfl⟩
    have e : y (t, ⟨_, hxD⟩) = (γ.comap F).sectionMap (t, x) := by
      refine Subtype.ext (Prod.ext (Prod.ext rfl hpx) ?_)
      change f.toFun (ξ.sectionMap x) = γ.sectionMap (F (t, x))
      rw [f.section_eq, hF t x (hCN hx)]
    rw [e]
    exact hW₀s ⟨(t, x), ⟨mem_univ _, hx⟩, rfl⟩
  · rintro _ ⟨z, -, rfl⟩; exact z.2.1
  · rintro t _ ⟨z, hz, rfl⟩
    have hm := hz t
    obtain ⟨h, -, he⟩ := hW₀f _ hm
    refine hG t z.1 z.2.1 (y (t, z)) rfl (hW₀Φ hm) fun w hw => ?_
    rw [← hw, he]
    exact (hfv ⟨y (t, z), h⟩).2.2

end Novikov
