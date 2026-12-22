module

public import Novikov.RealizationModel
public import Novikov.TopologicalPontryagin
public import Novikov.TopologicalBordism.LocalTrivialization
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology Convexity

namespace Novikov

abbrev Delta (n : SimplexCategory) := StdSimplex ℝ (Fin (n.len + 1))

abbrev RealFiber (k : ℕ) := Fin k → ℝ

def deltaMap {m n : SimplexCategory} (α : m ⟶ n) : C(Delta m, Delta n) :=
  ⟨StdSimplex.map α, StdSimplex.continuous_map ℝ α⟩

theorem deltaMap_id (n : SimplexCategory) (t : Delta n) : deltaMap (𝟙 n) t = t :=
  StdSimplex.map_id t

theorem deltaMap_comp {l m n : SimplexCategory} (β : l ⟶ m) (α : m ⟶ n) (t : Delta l) :
    deltaMap (β ≫ α) t = deltaMap α (deltaMap β t) :=
  StdSimplex.map_comp t β α

def fiberAt {X : Type*} [TopologicalSpace X] {k : ℕ} (f : FiberHomeomorphism X (RealFiber k))
    (x : X) : RealFiber k ≃ₜ RealFiber k where
  toFun v := (f.val (x, v)).2
  invFun v := (f.val.symm (x, v)).2
  left_inv v := by
    have h : f.val (x, v) = (x, (f.val (x, v)).2) := Prod.ext (f.property.1 _) rfl
    change (f.val.symm (x, (f.val (x, v)).2)).2 = v
    rw [← h, f.val.symm_apply_apply]
  right_inv v := by
    have h : f.val.symm (x, v) = (x, (f.val.symm (x, v)).2) := by
      refine Prod.ext ?_ rfl
      have := f.property.1 (f.val.symm (x, v))
      rw [f.val.apply_symm_apply] at this
      exact this.symm
    change (f.val (x, (f.val.symm (x, v)).2)).2 = v
    rw [← h, f.val.apply_symm_apply]
  continuous_toFun := continuous_snd.comp (f.val.continuous.comp
    (continuous_const.prodMk continuous_id))
  continuous_invFun := continuous_snd.comp (f.val.symm.continuous.comp
    (continuous_const.prodMk continuous_id))

theorem fiberAt_zero {X : Type*} [TopologicalSpace X] {k : ℕ}
    (f : FiberHomeomorphism X (RealFiber k)) (x : X) : fiberAt f x 0 = 0 :=
  congrArg Prod.snd (f.property.2 x)

structure SimplicialTwist (S : SSet.{0}) (k : ℕ) where
  map : ∀ {m n : SimplexCategory}, (m ⟶ n) → S.obj (op n) →
    FiberHomeomorphism (Delta m) (RealFiber k)
  cocycle : ∀ {l m n : SimplexCategory} (β : l ⟶ m) (α : m ⟶ n) (x : S.obj (op n)) (t : Delta l)
    (v : RealFiber k), fiberAt (map (β ≫ α) x) t v =
      fiberAt (map β (S.map α.op x)) t (fiberAt (map α x) (deltaMap β t) v)

namespace SimplicialTwist

variable {S : SSet.{0}} {k : ℕ} (τ : SimplicialTwist S k)

def transition {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) (t : Delta m) :
    RealFiber k ≃ₜ RealFiber k := fiberAt (τ.map α x) t

theorem transition_id {n : SimplexCategory} (x : S.obj (op n)) (t : Delta n) (v : RealFiber k) :
    τ.transition (𝟙 n) x t v = v := by
  have hx : S.map (𝟙 n).op x = x := by
    rw [op_id, S.map_id]
    rfl
  have h := τ.cocycle (𝟙 n) (𝟙 n) x t v
  rw [hx, deltaMap_id, Category.id_comp] at h
  exact ((τ.transition (𝟙 n) x t).injective h).symm

def Raw (_τ : SimplicialTwist S k) :=
  Σ n : SimplexCategory, Σ _ : S.obj (op n), Delta n × RealFiber k

instance : TopologicalSpace τ.Raw :=
  inferInstanceAs (TopologicalSpace
    (Σ n : SimplexCategory, Σ _ : S.obj (op n), Delta n × RealFiber k))

def raw (n : SimplexCategory) (x : S.obj (op n)) (t : Delta n) (v : RealFiber k) : τ.Raw :=
  ⟨n, x, (t, v)⟩

inductive Glue : τ.Raw → τ.Raw → Prop
  | step {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) (t : Delta m) (v : RealFiber k) :
      Glue (τ.raw m (S.map α.op x) t (τ.transition α x t v)) (τ.raw n x (deltaMap α t) v)

def Total := Quot τ.Glue

instance : TopologicalSpace τ.Total := inferInstanceAs (TopologicalSpace (Quot τ.Glue))

def point (n : SimplexCategory) (x : S.obj (op n)) (t : Delta n) (v : RealFiber k) : τ.Total :=
  Quot.mk _ (τ.raw n x t v)

theorem continuous_point (n : SimplexCategory) (x : S.obj (op n)) :
    Continuous (fun z : Delta n × RealFiber k => τ.point n x z.1 z.2) :=
  continuous_quot_mk.comp
    ((continuous_sigmaMk (σ := fun n : SimplexCategory =>
      Σ _ : S.obj (op n), Delta n × RealFiber k) (i := n)).comp
      (continuous_sigmaMk (σ := fun _ : S.obj (op n) => Delta n × RealFiber k) (i := x)))

theorem point_step {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) (t : Delta m)
    (v : RealFiber k) :
    τ.point m (S.map α.op x) t (τ.transition α x t v) = τ.point n x (deltaMap α t) v :=
  Quot.sound (Glue.step α x t v)

theorem base_step {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) (t : Delta m) :
    realizationModelMk S m (S.map α.op x) t = realizationModelMk S n x (deltaMap α t) :=
  Quot.sound (RealizationRelation.step α x t)

def projection : C(τ.Total, RealizationModel S) :=
  ⟨Quot.lift (fun r : τ.Raw => realizationModelMk S r.1 r.2.1 r.2.2.1) (by
    intro a b h
    cases h with
    | step α x t v => exact base_step α x t), by
    refine isQuotientMap_quot_mk.continuous_iff.mpr ?_
    change Continuous fun r : Σ n : SimplexCategory, Σ _ : S.obj (op n), Delta n × RealFiber k =>
      realizationModelMk S r.1 r.2.1 r.2.2.1
    refine continuous_sigma fun n => continuous_sigma fun x => ?_
    exact (realizationModelSimplex S n x).continuous.comp continuous_fst⟩

def zeroRaw (r : RealizationRaw S) : τ.Total := τ.point r.1 r.2.1 r.2.2 0

def zeroSection : C(RealizationModel S, τ.Total) :=
  ⟨Quot.lift τ.zeroRaw (by
    intro a b h
    cases h with
    | step α x t =>
      change τ.point _ (S.map α.op x) t 0 = τ.point _ x (deltaMap α t) 0
      have h := τ.point_step α x t 0
      rwa [show τ.transition α x t 0 = 0 from fiberAt_zero _ _] at h), by
    refine isQuotientMap_quot_mk.continuous_iff.mpr ?_
    change Continuous fun r : Σ n : SimplexCategory, Σ _ : S.obj (op n), Delta n =>
      τ.point r.1 r.2.1 r.2.2 0
    refine continuous_sigma fun n => continuous_sigma fun x => ?_
    exact (τ.continuous_point n x).comp (continuous_id.prodMk continuous_const)⟩

theorem projection_zeroSection (b : RealizationModel S) : τ.projection (τ.zeroSection b) = b := by
  obtain ⟨r, rfl⟩ := Quot.mk_surjective b
  rfl

structure Chart where
  W : ∀ n : SimplexCategory, S.obj (op n) → Delta n → Prop
  F : ∀ n : SimplexCategory, S.obj (op n) → Delta n → (RealFiber k ≃ₜ RealFiber k)
  W_step : ∀ {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) (t : Delta m),
    W m (S.map α.op x) t ↔ W n x (deltaMap α t)
  F_step : ∀ {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) (t : Delta m)
    (v : RealFiber k), W n x (deltaMap α t) →
      F m (S.map α.op x) t (τ.transition α x t v) = F n x (deltaMap α t) v
  F_zero : ∀ n x t, F n x t 0 = 0
  isOpen_W : ∀ n x, IsOpen {t | W n x t}
  continuousOn_F : ∀ n x, ContinuousOn (fun z : Delta n × RealFiber k => F n x z.1 z.2)
    {z | W n x z.1}
  continuousOn_F_symm : ∀ n x, ContinuousOn
    (fun z : Delta n × RealFiber k => (F n x z.1).symm z.2) {z | W n x z.1}

namespace Chart

variable {τ} (c : τ.Chart)

def baseSet : Set (RealizationModel S) :=
  {b | Quot.lift (fun r : RealizationRaw S => c.W r.1 r.2.1 r.2.2) (by
    intro a b h
    cases h with
    | step α x t => exact propext (c.W_step α x t)) b}

theorem isOpen_baseSet : IsOpen c.baseSet := by
  refine isQuotientMap_quot_mk.isOpen_preimage.mp ?_
  change IsOpen (Set.ofPred fun r : (Σ n : SimplexCategory, Σ _ : S.obj (op n), Delta n) =>
    c.W r.1 r.2.1 r.2.2)
  refine isOpen_sigma_iff.mpr fun n => isOpen_sigma_iff.mpr fun x => ?_
  exact c.isOpen_W n x

def totalSet : Set τ.Total := τ.projection ⁻¹' c.baseSet

theorem isOpen_totalSet : IsOpen c.totalSet :=
  c.isOpen_baseSet.preimage τ.projection.continuous

open Classical in
def coordRaw (r : τ.Raw) : RealizationModel S × RealFiber k :=
  (realizationModelMk S r.1 r.2.1 r.2.2.1,
    if c.W r.1 r.2.1 r.2.2.1 then c.F r.1 r.2.1 r.2.2.1 r.2.2.2 else 0)

open Classical in
def coord : τ.Total → RealizationModel S × RealFiber k :=
  Quot.lift c.coordRaw (by
    intro a b h
    cases h with
    | step α x t v =>
      refine Prod.ext (base_step α x t) ?_
      change (if c.W _ (S.map α.op x) t then c.F _ (S.map α.op x) t (τ.transition α x t v) else 0) =
        if c.W _ x (deltaMap α t) then c.F _ x (deltaMap α t) v else 0
      by_cases hw : c.W _ x (deltaMap α t)
      · rw [ite_eq_left ((c.W_step α x t).mpr hw), ite_eq_left hw, c.F_step α x t v hw]
      · rw [ite_eq_right fun h => hw ((c.W_step α x t).mp h), ite_eq_right hw])

theorem coord_point (n : SimplexCategory) (x : S.obj (op n)) (t : Delta n) (v : RealFiber k)
    (h : c.W n x t) : c.coord (τ.point n x t v) = (realizationModelMk S n x t, c.F n x t v) := by
  classical
  refine Prod.ext rfl ?_
  change (if c.W n x t then c.F n x t v else 0) = c.F n x t v
  exact ite_eq_left h

theorem coord_fst (z : τ.Total) : (c.coord z).1 = τ.projection z := by
  obtain ⟨r, rfl⟩ := Quot.mk_surjective z
  rfl

theorem continuousOn_coord : ContinuousOn c.coord c.totalSet := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hq : IsQuotientMap (c.totalSet.restrictPreimage (Quot.mk τ.Glue)) :=
    isQuotientMap_quot_mk.restrictPreimage_isOpen c.isOpen_totalSet
  refine hq.continuous_iff.mpr ?_
  have hr : ContinuousOn c.coordRaw {r : τ.Raw | c.W r.1 r.2.1 r.2.2.1} := by
    intro r hr
    obtain ⟨n, x, t, v⟩ := r
    have hs : IsOpenEmbedding (fun z : Delta n × RealFiber k => τ.raw n x z.1 z.2) :=
      (IsOpenEmbedding.sigmaMk (σ := fun n : SimplexCategory =>
        Σ _ : S.obj (op n), Delta n × RealFiber k) (i := n)).comp
        (IsOpenEmbedding.sigmaMk (σ := fun _ : S.obj (op n) => Delta n × RealFiber k) (i := x))
    refine ContinuousAt.continuousWithinAt ?_
    change ContinuousAt c.coordRaw (τ.raw n x t v)
    have ho : IsOpen {z : Delta n × RealFiber k | c.W n x z.1} :=
      (c.isOpen_W n x).preimage continuous_fst
    have h₁ : ContinuousOn (fun z : Delta n × RealFiber k =>
        (realizationModelMk S n x z.1, c.F n x z.1 z.2)) {z | c.W n x z.1} :=
      ((realizationModelSimplex S n x).continuous.comp continuous_fst).continuousOn.prodMk
        (c.continuousOn_F n x)
    have h₂ : ContinuousOn (fun z : Delta n × RealFiber k => c.coordRaw (τ.raw n x z.1 z.2))
        {z | c.W n x z.1} := h₁.congr fun z hz => by
      classical
      exact Prod.ext rfl (ite_eq_left hz)
    exact (hs.continuousAt_iff (g := c.coordRaw) (x := (t, v))).mp
      (h₂.continuousAt (ho.mem_nhds hr))
  exact continuousOn_iff_continuous_domRestrict.mp hr

def inverseRaw (p : RealizationRaw S) (w : RealFiber k) : τ.Total :=
  τ.point p.1 p.2.1 p.2.2 ((c.F p.1 p.2.1 p.2.2).symm w)

theorem inverseRaw_step {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) (t : Delta m)
    (w : RealFiber k) (h : c.W n x (deltaMap α t)) :
    c.inverseRaw (realizationRawMk S m (S.map α.op x) t) w =
      c.inverseRaw (realizationRawMk S n x (deltaMap α t)) w := by
  change τ.point m (S.map α.op x) t ((c.F m (S.map α.op x) t).symm w) =
    τ.point n x (deltaMap α t) ((c.F n x (deltaMap α t)).symm w)
  have e : (c.F m (S.map α.op x) t).symm w =
      τ.transition α x t ((c.F n x (deltaMap α t)).symm w) := by
    refine (c.F m (S.map α.op x) t).symm_apply_eq.mpr ?_
    rw [c.F_step α x t _ h, Homeomorph.apply_symm_apply]
  rw [e, τ.point_step]

open Classical in
def inverse (b : RealizationModel S) (w : RealFiber k) : τ.Total :=
  Quot.lift (fun p : RealizationRaw S =>
      if c.W p.1 p.2.1 p.2.2 then c.inverseRaw p w else τ.zeroRaw p) (by
    intro a a' h
    cases h with
    | step α x t =>
      change (if c.W _ (S.map α.op x) t then _ else _) = if c.W _ x (deltaMap α t) then _ else _
      by_cases hw : c.W _ x (deltaMap α t)
      · rw [ite_eq_left ((c.W_step α x t).mpr hw), ite_eq_left hw]
        exact c.inverseRaw_step α x t w hw
      · rw [ite_eq_right fun h => hw ((c.W_step α x t).mp h), ite_eq_right hw]
        change τ.point _ (S.map α.op x) t 0 = τ.point _ x (deltaMap α t) 0
        have e := τ.point_step α x t 0
        rwa [show τ.transition α x t 0 = 0 from fiberAt_zero _ _] at e) b

theorem inverse_mk (n : SimplexCategory) (x : S.obj (op n)) (t : Delta n) (w : RealFiber k)
    (h : c.W n x t) :
    c.inverse (realizationModelMk S n x t) w = τ.point n x t ((c.F n x t).symm w) := by
  classical
  change (if c.W n x t then c.inverseRaw (realizationRawMk S n x t) w else _) = _
  exact ite_eq_left h

theorem projection_inverse (b : RealizationModel S) (w : RealFiber k) :
    τ.projection (c.inverse b w) = b := by
  obtain ⟨p, rfl⟩ := Quot.mk_surjective b
  classical
  change τ.projection (if c.W p.1 p.2.1 p.2.2 then c.inverseRaw p w else τ.zeroRaw p) = _
  split <;> rfl

theorem coord_inverse (b : RealizationModel S) (hb : b ∈ c.baseSet) (w : RealFiber k) :
    c.coord (c.inverse b w) = (b, w) := by
  obtain ⟨⟨n, x, t⟩, rfl⟩ := Quot.mk_surjective b
  have h : c.W n x t := hb
  change c.coord (c.inverse (realizationModelMk S n x t) w) = (realizationModelMk S n x t, w)
  rw [c.inverse_mk n x t w h, c.coord_point n x t _ h, Homeomorph.apply_symm_apply]

theorem inverse_coord (z : τ.Total) (hz : z ∈ c.totalSet) :
    c.inverse (c.coord z).1 (c.coord z).2 = z := by
  obtain ⟨⟨n, x, t, v⟩, rfl⟩ := Quot.mk_surjective z
  have h : c.W n x t := hz
  change c.inverse (c.coord (τ.point n x t v)).1 (c.coord (τ.point n x t v)).2 = τ.point n x t v
  rw [c.coord_point n x t v h]
  change c.inverse (realizationModelMk S n x t) (c.F n x t v) = τ.point n x t v
  rw [c.inverse_mk n x t _ h, Homeomorph.symm_apply_apply]

theorem continuous_inverse :
    Continuous (fun z : c.baseSet × RealFiber k => c.inverse z.1 z.2) := by
  have hq : IsQuotientMap (c.baseSet.restrictPreimage
      (Quot.mk (RealizationRelation S))) :=
    isQuotientMap_quot_mk.restrictPreimage_isOpen c.isOpen_baseSet
  refine hq.continuous_lift_prod_left ?_
  let V : Set (RealizationRaw S × RealFiber k) := {z | c.W z.1.1 z.1.2.1 z.1.2.2}
  have hV : ContinuousOn (fun z : RealizationRaw S × RealFiber k => c.inverse
      (Quot.mk _ z.1) z.2) V := by
    rintro ⟨⟨n, x, t⟩, w⟩ h
    refine ContinuousAt.continuousWithinAt ?_
    have hs : IsOpenEmbedding (Prod.map (fun t : Delta n => realizationRawMk S n x t)
        (id : RealFiber k → RealFiber k)) :=
      ((IsOpenEmbedding.sigmaMk (σ := fun n : SimplexCategory =>
        Σ _ : S.obj (op n), Delta n) (i := n)).comp
        (IsOpenEmbedding.sigmaMk (σ := fun _ : S.obj (op n) => Delta n) (i := x))).prodMap
        IsOpenEmbedding.id
    have ho : IsOpen {z : Delta n × RealFiber k | c.W n x z.1} :=
      (c.isOpen_W n x).preimage continuous_fst
    have h₁ : ContinuousOn (fun z : Delta n × RealFiber k =>
        τ.point n x z.1 ((c.F n x z.1).symm z.2)) {z | c.W n x z.1} :=
      (τ.continuous_point n x).comp_continuousOn
        (continuous_fst.continuousOn.prodMk (c.continuousOn_F_symm n x))
    have h₂ : ContinuousOn (fun z : Delta n × RealFiber k =>
        c.inverse (realizationModelMk S n x z.1) z.2) {z | c.W n x z.1} :=
      h₁.congr fun z hz => c.inverse_mk n x z.1 z.2 hz
    exact (hs.continuousAt_iff (g := fun z : RealizationRaw S × RealFiber k =>
      c.inverse (Quot.mk _ z.1) z.2) (x := (t, w))).mp (h₂.continuousAt (ho.mem_nhds h))
  exact hV.comp_continuous
    (f := fun z : (Quot.mk (RealizationRelation S) ⁻¹' c.baseSet) × RealFiber k =>
      ((z.1 : RealizationRaw S), z.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) fun z => z.1.property

def homeomorph : c.totalSet ≃ₜ c.baseSet × RealFiber k where
  toFun z := (⟨(c.coord z.val).1, by
    rw [c.coord_fst z.val]
    exact z.property⟩, (c.coord z.val).2)
  invFun z := ⟨c.inverse z.1.val z.2, by
    change τ.projection (c.inverse z.1.val z.2) ∈ c.baseSet
    rw [c.projection_inverse]
    exact z.1.property⟩
  left_inv z := by
    refine Subtype.ext_iff.mpr ?_
    exact c.inverse_coord z.val z.property
  right_inv z := by
    have h : c.coord (c.inverse z.1.val z.2) = (z.1.val, z.2) :=
      c.coord_inverse z.1.val z.1.property z.2
    refine Prod.ext_iff.mpr ⟨Subtype.ext_iff.mpr ?_, ?_⟩
    · change (c.coord (c.inverse z.1.val z.2)).1 = z.1.val
      rw [h]
    · change (c.coord (c.inverse z.1.val z.2)).2 = z.2
      rw [h]
  continuous_toFun := by
    have h : Continuous (fun z : c.totalSet => c.coord z.val) :=
      continuousOn_iff_continuous_domRestrict.mp c.continuousOn_coord
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_fst.comp h) _)
      (continuous_snd.comp h)
  continuous_invFun := by
    have h : Continuous (fun z : c.baseSet × RealFiber k => c.inverse z.1.val z.2) :=
      c.continuous_inverse
    exact Continuous.subtype_mk h _

end Chart

def microbundle (h : ∀ b : RealizationModel S, ∃ c : τ.Chart, b ∈ c.baseSet) :
    TopologicalMicrobundle (RealizationModel S) τ.Total (RealFiber k) where
  sectionMap := τ.zeroSection
  projection := τ.projection
  projection_section := τ.projection_zeroSection
  localCoordinates b := by
    obtain ⟨c, hb⟩ := h b
    have hz : τ.zeroSection b ∈ c.totalSet := by
      change τ.projection (τ.zeroSection b) ∈ c.baseSet
      rwa [τ.projection_zeroSection]
    obtain ⟨e, he, hv⟩ := exists_trivialization_along (Subtype.val : c.totalSet → τ.Total)
      c.isOpen_totalSet.isOpenEmbedding_subtypeVal (Subtype.val : c.baseSet → RealizationModel S)
      c.isOpen_baseSet.isOpenEmbedding_subtypeVal c.homeomorph.toOpenPartialHomeomorph
      ⟨τ.zeroSection b, hz⟩ (mem_univ _)
    refine ⟨e, he, fun z hz' => ?_, fun y hy => ?_⟩
    · obtain ⟨a, -, rfl, ha⟩ := hv z hz'
      rw [ha]
      exact c.coord_fst a.val
    · obtain ⟨a, -, ha, ha'⟩ := hv _ hy
      rw [ha']
      have e₁ : c.coord a.val = (y, 0) := by
        rw [ha]
        obtain ⟨⟨n, x, t⟩, rfl⟩ := Quot.mk_surjective y
        have hw : c.W n x t := by
          have := a.property
          change τ.projection a.val ∈ c.baseSet at this
          rw [ha] at this
          exact this
        change c.coord (τ.point n x t 0) = (realizationModelMk S n x t, 0)
        rw [c.coord_point n x t 0 hw, c.F_zero]
      exact e₁

theorem isClosed_range_zeroSection
    (h : ∀ b : RealizationModel S, ∃ c : τ.Chart, b ∈ c.baseSet) :
    IsClosed (range τ.zeroSection) := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun z hz => ?_)
  obtain ⟨c, hb⟩ := h (τ.projection z)
  have hc : ContinuousOn (fun w => (c.coord w).2) c.totalSet :=
    continuous_snd.comp_continuousOn c.continuousOn_coord
  refine ⟨c.totalSet ∩ (fun w => (c.coord w).2) ⁻¹' {0}ᶜ, ?_,
    hc.isOpen_inter_preimage c.isOpen_totalSet isOpen_compl_singleton, hb, ?_⟩
  · rintro w ⟨hw, hw0⟩ ⟨y, rfl⟩
    apply hw0
    have hy : y ∈ c.baseSet := by
      change τ.projection (τ.zeroSection y) ∈ c.baseSet at hw
      rwa [τ.projection_zeroSection] at hw
    obtain ⟨⟨n, x, t⟩, rfl⟩ := Quot.mk_surjective y
    change (c.coord (τ.point n x t 0)).2 = 0
    rw [c.coord_point n x t 0 hy]
    exact c.F_zero _ _ _
  · intro h0
    apply hz
    refine ⟨τ.projection z, ?_⟩
    have h₁ := c.inverse_coord z hb
    rw [show (c.coord z).2 = 0 from h0, c.coord_fst] at h₁
    refine Eq.trans ?_ h₁
    obtain ⟨⟨n, x, t⟩, hr⟩ := Quot.mk_surjective (τ.projection z)
    have hw : c.W n x t := by
      have h₂ : realizationModelMk S n x t = τ.projection z := hr
      have : realizationModelMk S n x t ∈ c.baseSet := h₂.symm ▸ hb
      exact this
    rw [← hr]
    change τ.point n x t 0 = c.inverse (realizationModelMk S n x t) 0
    rw [c.inverse_mk n x t 0 hw]
    congr 1
    exact ((c.F n x t).symm_apply_eq.mpr (c.F_zero n x t).symm).symm

end SimplicialTwist

end Novikov
