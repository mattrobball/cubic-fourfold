module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.global_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Unit
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.HilbertCycleOfClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_indexed_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change.api
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.canonical_cohomology_pullback
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.chartLiftCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.module_pullback_transport
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.square_category.api
public section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

/-- The underlying scheme of a scheme étale chart. -/
noncomputable abbrev chartScheme {X : AlgSpace.{u}} (A : Charts X) : Scheme.{u} := A.U

/-- The map from a chart to a scheme, with the chart scheme as its source. -/
noncomputable abbrev chartBaseTo {X : AlgSpace.{u}} {Z : Scheme.{u}}
    (A : Charts X) (g : X ⟶ AlgSpace.ofScheme.obj Z) : chartScheme A ⟶ Z :=
  schemeChartToBase A (algebraicSpaceStackMap g)

/-- The left chart of a square of étale charts. -/
noncomputable abbrev squareLeftChart {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (W : (inverseImageSquareCategory X₁ X₂ c).1) : Charts X₁ :=
  W.obj.left

/-- The right chart of a square of étale charts. -/
noncomputable abbrev squareRightChart {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (W : (inverseImageSquareCategory X₁ X₂ c).1) : Charts X₂ :=
  W.obj.right

/-- The underlying scheme of the left chart of a square of étale charts. -/
noncomputable abbrev squareLeft {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (W : (inverseImageSquareCategory X₁ X₂ c).1) : Scheme.{u} :=
  chartScheme (squareLeftChart c W)

/-- The underlying scheme of the right chart of a square of étale charts. -/
noncomputable abbrev squareRight {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (W : (inverseImageSquareCategory X₁ X₂ c).1) : Scheme.{u} :=
  chartScheme (squareRightChart c W)

/-- The chart map of a square of étale charts. -/
noncomputable abbrev squareChartMap {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (W : (inverseImageSquareCategory X₁ X₂ c).1) : squareLeft c W ⟶ squareRight c W :=
  AlgSpace.ofScheme.preimage
    (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom)

/-- The map from the left chart of a square to a scheme. -/
noncomputable abbrev chartBaseLeft {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (W : (inverseImageSquareCategory X₁ X₂ c).1) {Z : Scheme.{u}}
    (g : X₁ ⟶ AlgSpace.ofScheme.obj Z) : squareLeft c W ⟶ Z :=
  chartBaseTo (squareLeftChart c W) g

/-- The map from the right chart of a square to a scheme. -/
noncomputable abbrev chartBaseRight {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (W : (inverseImageSquareCategory X₁ X₂ c).1) {Z : Scheme.{u}}
    (g : X₂ ⟶ AlgSpace.ofScheme.obj Z) : squareRight c W ⟶ Z :=
  chartBaseTo (squareRightChart c W) g

/-- The restriction map between the left charts of two squares. -/
noncomputable abbrev squareRestrictLeftChart {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {W' W : (inverseImageSquareCategory X₁ X₂ c).1} (β : W' ⟶ W) :
    squareLeftChart c W' ⟶ squareLeftChart c W :=
  β.hom.left

/-- The restriction map between the right charts of two squares. -/
noncomputable abbrev squareRestrictRightChart {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {W' W : (inverseImageSquareCategory X₁ X₂ c).1} (β : W' ⟶ W) :
    squareRightChart c W' ⟶ squareRightChart c W :=
  β.hom.right

/-- The scheme morphism between the underlying schemes of the left charts of two
squares. -/
noncomputable abbrev squareRestrictLeft {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {W' W : (inverseImageSquareCategory X₁ X₂ c).1} (β : W' ⟶ W) :
    squareLeft c W' ⟶ squareLeft c W :=
  AlgSpace.ofScheme.preimage
    (W'.obj.left.chart.inv ≫ β.hom.left.hom.φ ≫ W.obj.left.chart.hom)

/-- The scheme morphism between the underlying schemes of the right charts of two
squares. -/
noncomputable abbrev squareRestrictRight {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {W' W : (inverseImageSquareCategory X₁ X₂ c).1} (β : W' ⟶ W) :
    squareRight c W' ⟶ squareRight c W :=
  AlgSpace.ofScheme.preimage
    (W'.obj.right.chart.inv ≫ β.hom.right.hom.φ ≫ W.obj.right.chart.hom)

/-- The chart identification of a coefficient section, with its value viewed as a
morphism between pullbacks along the scheme chart maps to the bases. -/
noncomputable abbrev coefficientChartMap
    {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    (J : T.Modules) (hJ : J.IsQuasicoherent)
    {X : AlgSpace.{u}} (bX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T)
    (hπ : π ≫ AlgSpace.ofScheme.map b = bX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = bX)
    (A : Charts X)
    (D : (coefficientSheaf q b J hJ X bX π hπ f hf).val.obj (op A)) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    (Scheme.Modules.pullback (chartBaseTo A f)).obj Ω ⟶
      (Scheme.Modules.pullback (chartBaseTo A π)).obj J :=
  (coefficientChartEquiv q b J hJ X bX π hπ f hf A) D

theorem schemeChartToBase_square_comp_y {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {Y : Scheme.{u}} (W : (inverseImageSquareCategory X₁ X₂ c).1)
    (g₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y) :
    AlgSpace.ofScheme.preimage (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom) ≫
        schemeChartToBase W.obj.right (algebraicSpaceStackMap g₂) =
      schemeChartToBase W.obj.left (algebraicSpaceStackMap (c ≫ g₂)) := by
  apply yoneda.map_injective
  have hL : yoneda.map (AlgSpace.ofScheme.preimage (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom)) =
      (W.obj.left.chart.inv.hom : CategoryTheory.yoneda.obj W.obj.left.U ⟶ W.obj.left.object.V.obj) ≫
        W.obj.hom.hom ≫
        (W.obj.right.chart.hom.hom : W.obj.right.object.V.obj ⟶
          CategoryTheory.yoneda.obj W.obj.right.U) := by
    show yoneda.map (AlgSpace.ofScheme.preimage
      (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom)) = _
    rw [← AlgSpace.ofScheme_map_hom, Functor.map_preimage]
    rfl
  have eR : yoneda.map (schemeChartToBase W.obj.right (algebraicSpaceStackMap g₂)) =
      homOfStrongTrans (W.obj.right.toX.vcomp (algebraicSpaceStackMap g₂)) :=
    Functor.map_preimage yoneda _
  have eL : yoneda.map (schemeChartToBase W.obj.left (algebraicSpaceStackMap (c ≫ g₂))) =
      homOfStrongTrans (W.obj.left.toX.vcomp (algebraicSpaceStackMap (c ≫ g₂))) :=
    Functor.map_preimage yoneda _
  rw [Functor.map_comp, hL, eR, eL]
  ext T h
  have hR : W.obj.right.chart.hom.hom ≫ W.obj.right.chart.inv.hom =
      𝟙 W.obj.right.object.V.obj :=
    ObjectProperty.isoHom_inv_id_hom W.obj.right.chart
  have cR : ∀ y : W.obj.right.object.V.obj.obj T,
      W.obj.right.chart.inv.hom.app T (W.obj.right.chart.hom.hom.app T y) = y := fun y => by
    have hh := congrArg
      (fun m : W.obj.right.object.V.obj ⟶ W.obj.right.object.V.obj => m.app T y) hR
    exact hh
  have hpt : ∀ x : W.obj.left.object.V.obj.obj T,
      (W.obj.right.object.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk (W.obj.hom.hom.app T x))) =
        ((Pseudofunctor.ofPresheafMap c.hom).app ⟨T⟩).toFunctor.obj
          ((W.obj.left.object.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
    intro x
    apply ULift.ext
    apply Discrete.ext
    exact W.property T x
  dsimp only [homOfStrongTrans]
  show pt (yoneda.obj Y) (((W.obj.right.toX.vcomp
        (algebraicSpaceStackMap g₂)).app { as := T }).toFunctor.obj
        ⟨⟨W.obj.right.chart.hom.hom.app T
          (W.obj.hom.hom.app T (W.obj.left.chart.inv.hom.app T h))⟩⟩) =
      pt (yoneda.obj Y) (((W.obj.left.toX.vcomp
        (algebraicSpaceStackMap (c ≫ g₂))).app { as := T }).toFunctor.obj ⟨⟨h⟩⟩)
  have eRv : ((W.obj.right.toX.vcomp (algebraicSpaceStackMap g₂)).app { as := T }).toFunctor.obj
        ⟨⟨W.obj.right.chart.hom.hom.app T
          (W.obj.hom.hom.app T (W.obj.left.chart.inv.hom.app T h))⟩⟩ =
      ((algebraicSpaceStackMap g₂).app { as := T }).toFunctor.obj
        ((W.obj.right.object.v.app { as := T }).toFunctor.obj
          ⟨⟨W.obj.hom.hom.app T (W.obj.left.chart.inv.hom.app T h)⟩⟩) := by
    show ((algebraicSpaceStackMap g₂).app { as := T }).toFunctor.obj
        ((W.obj.right.object.v.app { as := T }).toFunctor.obj
          ⟨⟨W.obj.right.chart.inv.hom.app T
            (W.obj.right.chart.hom.hom.app T
              (W.obj.hom.hom.app T (W.obj.left.chart.inv.hom.app T h)))⟩⟩) = _
    rw [cR]
  have eLv : ((W.obj.left.toX.vcomp (algebraicSpaceStackMap (c ≫ g₂))).app { as := T }).toFunctor.obj ⟨⟨h⟩⟩ =
      ((algebraicSpaceStackMap (c ≫ g₂)).app { as := T }).toFunctor.obj
        ((W.obj.left.object.v.app { as := T }).toFunctor.obj
          ⟨⟨W.obj.left.chart.inv.hom.app T h⟩⟩) := rfl
  have hcomp : ((algebraicSpaceStackMap (c ≫ g₂)).app { as := T }).toFunctor.obj
        ((W.obj.left.object.v.app { as := T }).toFunctor.obj
          ⟨⟨W.obj.left.chart.inv.hom.app T h⟩⟩) =
      ((algebraicSpaceStackMap g₂).app { as := T }).toFunctor.obj
        (((algebraicSpaceStackMap c).app { as := T }).toFunctor.obj
          ((W.obj.left.object.v.app { as := T }).toFunctor.obj
            ⟨⟨W.obj.left.chart.inv.hom.app T h⟩⟩)) := rfl
  rw [eRv, hpt, eLv, hcomp]
  rfl

theorem schemeChartToBase_square_comp_t {X₁ X₂ : AlgSpace.{u}} {T₁ T₂ : Scheme.{u}}
    (c : X₁ ⟶ X₂) (W : (inverseImageSquareCategory X₁ X₂ c).1)
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁) (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (a : T₁ ⟶ T₂) (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a) :
    AlgSpace.ofScheme.preimage (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom) ≫
        schemeChartToBase W.obj.right (algebraicSpaceStackMap π₂) =
      schemeChartToBase W.obj.left (algebraicSpaceStackMap π₁) ≫ a := by
  apply yoneda.map_injective
  have hL : yoneda.map (AlgSpace.ofScheme.preimage (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom)) =
      (W.obj.left.chart.inv.hom : CategoryTheory.yoneda.obj W.obj.left.U ⟶ W.obj.left.object.V.obj) ≫
        W.obj.hom.hom ≫
        (W.obj.right.chart.hom.hom : W.obj.right.object.V.obj ⟶
          CategoryTheory.yoneda.obj W.obj.right.U) := by
    show yoneda.map (AlgSpace.ofScheme.preimage
      (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom)) = _
    rw [← AlgSpace.ofScheme_map_hom, Functor.map_preimage]
    rfl
  have eR : yoneda.map (schemeChartToBase W.obj.right (algebraicSpaceStackMap π₂)) =
      homOfStrongTrans (W.obj.right.toX.vcomp (algebraicSpaceStackMap π₂)) :=
    Functor.map_preimage yoneda _
  have eRA : yoneda.map (schemeChartToBase W.obj.left (algebraicSpaceStackMap π₁) ≫ a) =
      homOfStrongTrans (W.obj.left.toX.vcomp
        (algebraicSpaceStackMap (π₁ ≫ AlgSpace.ofScheme.map a))) := by
    have e1 : yoneda.map (schemeChartToBase W.obj.left (algebraicSpaceStackMap π₁)) =
        homOfStrongTrans (W.obj.left.toX.vcomp (algebraicSpaceStackMap π₁)) :=
      Functor.map_preimage yoneda _
    rw [Functor.map_comp, e1]
    ext T h
    dsimp only [homOfStrongTrans]
    rfl
  rw [Functor.map_comp, hL, eR, eRA]
  ext T h
  have hR : W.obj.right.chart.hom.hom ≫ W.obj.right.chart.inv.hom =
      𝟙 W.obj.right.object.V.obj :=
    ObjectProperty.isoHom_inv_id_hom W.obj.right.chart
  have cR : ∀ y : W.obj.right.object.V.obj.obj T,
      W.obj.right.chart.inv.hom.app T (W.obj.right.chart.hom.hom.app T y) = y := fun y => by
    have hh := congrArg
      (fun m : W.obj.right.object.V.obj ⟶ W.obj.right.object.V.obj => m.app T y) hR
    exact hh
  have hpt : ∀ x : W.obj.left.object.V.obj.obj T,
      (W.obj.right.object.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk (W.obj.hom.hom.app T x))) =
        ((Pseudofunctor.ofPresheafMap c.hom).app ⟨T⟩).toFunctor.obj
          ((W.obj.left.object.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
    intro x
    apply ULift.ext
    apply Discrete.ext
    exact W.property T x
  dsimp only [homOfStrongTrans]
  show pt (yoneda.obj T₂) (((W.obj.right.toX.vcomp
        (algebraicSpaceStackMap π₂)).app { as := T }).toFunctor.obj
        ⟨⟨W.obj.right.chart.hom.hom.app T
          (W.obj.hom.hom.app T (W.obj.left.chart.inv.hom.app T h))⟩⟩) =
      pt (yoneda.obj T₂) (((W.obj.left.toX.vcomp (algebraicSpaceStackMap
        (π₁ ≫ AlgSpace.ofScheme.map a))).app { as := T }).toFunctor.obj ⟨⟨h⟩⟩)
  have eRv : ((W.obj.right.toX.vcomp (algebraicSpaceStackMap π₂)).app { as := T }).toFunctor.obj
        ⟨⟨W.obj.right.chart.hom.hom.app T
          (W.obj.hom.hom.app T (W.obj.left.chart.inv.hom.app T h))⟩⟩ =
      ((algebraicSpaceStackMap π₂).app { as := T }).toFunctor.obj
        ((W.obj.right.object.v.app { as := T }).toFunctor.obj
          ⟨⟨W.obj.hom.hom.app T (W.obj.left.chart.inv.hom.app T h)⟩⟩) := by
    show ((algebraicSpaceStackMap π₂).app { as := T }).toFunctor.obj
        ((W.obj.right.object.v.app { as := T }).toFunctor.obj
          ⟨⟨W.obj.right.chart.inv.hom.app T
            (W.obj.right.chart.hom.hom.app T
              (W.obj.hom.hom.app T (W.obj.left.chart.inv.hom.app T h)))⟩⟩) = _
    rw [cR]
  have eLv : ((W.obj.left.toX.vcomp (algebraicSpaceStackMap
        (π₁ ≫ AlgSpace.ofScheme.map a))).app { as := T }).toFunctor.obj ⟨⟨h⟩⟩ =
      ((algebraicSpaceStackMap (π₁ ≫ AlgSpace.ofScheme.map a)).app { as := T }).toFunctor.obj
        ((W.obj.left.object.v.app { as := T }).toFunctor.obj
          ⟨⟨W.obj.left.chart.inv.hom.app T h⟩⟩) := rfl
  have hh := congrArg (fun g : X₁ ⟶ AlgSpace.ofScheme.obj T₂ =>
    ((algebraicSpaceStackMap g).app { as := T }).toFunctor.obj
      ((W.obj.left.object.v.app { as := T }).toFunctor.obj
        ⟨⟨W.obj.left.chart.inv.hom.app T h⟩⟩)) hcπ
  rw [eRv, hpt, eLv]
  exact congrArg (pt (yoneda.obj T₂)) hh


theorem obstructionCompatibleIdealMap {T₁ T₂ T₁' T₂' : Scheme.{u}} [IsAffine T₁] [IsAffine T₁'] [IsAffine T₂] [IsAffine T₂']
    (i₁ : T₁ ⟶ T₁') (hi₁ : IsSquareZeroThickening i₁)
    (i₂ : T₂ ⟶ T₂') (hi₂ : IsSquareZeroThickening i₂)
    (a : T₁ ⟶ T₂) (a' : T₁' ⟶ T₂') (ha : a ≫ i₂ = i₁ ≫ a') :
    ∃ k : (Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf,
      k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι := by
  haveI : IsClosedImmersion i₁ := hi₁.1
  haveI : IsClosedImmersion i₂ := hi₂.1
  -- The map on ideals induced by `a'`, through pullback of structure sheaves.
  set μ : (Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶
      (MonoidalCategoryStruct.tensorUnit T₁'.Modules) :=
    (Scheme.Modules.pullback a').map i₂.ker.sheafι ≫
      (Scheme.Modules.pullbackObjUnitIso a').hom with hμdef
  have hμ : ∀ (U : T₁'.Opens) (s : Γ((Scheme.Modules.pullback a').obj i₂.ker.sheaf, U)),
      Scheme.Modules.Hom.app μ U s ∈ i₁.ker.sections U := by
    intro U s
    apply AlgebraicGeometry.Scheme.IdealSheafData.mem_sections_of_forall_affineOpens
    intro V iVU
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.sections_eq_ideal,
      AlgebraicGeometry.Scheme.Hom.mem_ker_sections_iff]
    -- The pullback section over the affine open `V`, as a base change from global sections
    -- of the ideal sheaf on `T₂′`.
    have hVU : V ≤ a' ⁻¹ᵁ (⊤ : T₂'.Opens) := by simp
    let := (a'.appLE ⊤ V hVU).hom.toAlgebra
    let := Module.compHom Γ((Scheme.Modules.pullback a').obj i₂.ker.sheaf, V)
      (algebraMap Γ(T₂', ⊤) Γ(T₁', V))
    have : IsScalarTower Γ(T₂', ⊤) Γ(T₁', V)
        Γ((Scheme.Modules.pullback a').obj i₂.ker.sheaf, V) :=
      IsScalarTower.of_compHom _ _ _
    let φ : Γ(i₂.ker.sheaf, ⊤) →ₗ[Γ(T₂', ⊤)]
        Γ((Scheme.Modules.pullback a').obj i₂.ker.sheaf, V) :=
      { toFun := a'.pullbackSectionsLE i₂.ker.sheaf ⊤ V hVU
        map_add' := map_add _
        map_smul' := fun r s₀ ↦ (a'.pullbackSectionsLE i₂.ker.sheaf ⊤ V hVU).map_smulₛₗ r s₀ }
    have hBC := a'.isBaseChange_pullbackSectionsLE i₂.ker.sheaf
      (AlgebraicGeometry.isAffineOpen_top T₂') V.property hVU (fun _ ↦ rfl) φ (fun _ ↦ rfl)
    -- Vanishing on generators `pullbackSectionsLE s₀`.
    have hgen : ∀ s₀ : Γ(i₂.ker.sheaf, ⊤),
        i₁.app V (Scheme.Modules.Hom.app μ V (φ s₀)) = 0 := by
      intro s₀
      have ht0 : i₂.app ⊤ (i₂.ker.sheafι.app ⊤ s₀) = 0 :=
        (AlgebraicGeometry.Scheme.Hom.mem_ker_sections_iff i₂).mp
          (i₂.ker.sheafι_app_mem ⊤ s₀)
      have hφ : φ s₀ = a'.pullbackSectionsLE i₂.ker.sheaf ⊤ V hVU s₀ := rfl
      have step1 : Scheme.Modules.Hom.app μ ↑V (φ s₀) =
          a'.appLE ⊤ ↑V hVU (i₂.ker.sheafι.app ⊤ s₀) := by
        have e1 : Scheme.Modules.Hom.app μ ↑V (φ s₀) =
            ((Scheme.Modules.pullbackObjUnitIso a').hom.app ↑V)
              (a'.pullbackSectionsLE (SheafOfModules.unit T₂'.ringCatSheaf) ⊤ ↑V hVU
                (i₂.ker.sheafι.app ⊤ s₀)) := by
          rw [hφ, hμdef]
          exact congrArg _ (Scheme.Hom.pullbackSectionsLE_naturality a' i₂.ker.sheaf ⊤ ↑V hVU
            i₂.ker.sheafι s₀)
        rw [e1]
        exact HodgeAtoms.pullbackObjUnitIso_pullbackSectionsLE a' ⊤ ↑V hVU _
      rw [step1]
      have hnat : (i₁.app ↑V) (a'.appLE ⊤ ↑V hVU (i₂.ker.sheafι.app ⊤ s₀)) =
          T₁.presheaf.map ((TopologicalSpace.Opens.map i₁.base).map (homOfLE hVU).op.unop).op
            ((i₁.app (a' ⁻¹ᵁ ⊤)) (a'.app ⊤ (i₂.ker.sheafι.app ⊤ s₀))) := by
        have h1 : a'.appLE ⊤ ↑V hVU (i₂.ker.sheafι.app ⊤ s₀) =
            T₁'.presheaf.map (homOfLE hVU).op (a'.app ⊤ (i₂.ker.sheafι.app ⊤ s₀)) := by
          show (a'.app ⊤ ≫ T₁'.presheaf.map (homOfLE hVU).op) (i₂.ker.sheafι.app ⊤ s₀) = _
          rfl
        rw [h1, ← CategoryTheory.ConcreteCategory.comp_apply,
          ← CategoryTheory.ConcreteCategory.comp_apply, i₁.naturality (homOfLE hVU).op,
          CategoryTheory.ConcreteCategory.comp_apply]
      rw [hnat]
      have hcomp : (i₁.app (a' ⁻¹ᵁ ⊤)) (a'.app ⊤ (i₂.ker.sheafι.app ⊤ s₀)) =
          (a ≫ i₂).app ⊤ (i₂.ker.sheafι.app ⊤ s₀) := by
        have h2 : (i₁ ≫ a').app ⊤ (i₂.ker.sheafι.app ⊤ s₀) =
            (i₁.app (a' ⁻¹ᵁ ⊤)) (a'.app ⊤ (i₂.ker.sheafι.app ⊤ s₀)) := rfl
        rw [← h2, ← ha]
      rw [hcomp]
      have hcomp2 : (a ≫ i₂).app ⊤ (i₂.ker.sheafι.app ⊤ s₀) =
          a.app (i₂ ⁻¹ᵁ ⊤) (i₂.app ⊤ (i₂.ker.sheafι.app ⊤ s₀)) := rfl
      rw [hcomp2, ht0]
      have hz1 : (a.app (i₂ ⁻¹ᵁ ⊤)) (0 : Γ(T₂, i₂ ⁻¹ᵁ ⊤)) = 0 := map_zero _
      have hz2 : (T₁.presheaf.map ((TopologicalSpace.Opens.map i₁.base).map
            (homOfLE hVU).op.unop).op) (0 : Γ(T₁, i₁ ⁻¹ᵁ (a' ⁻¹ᵁ ⊤))) = 0 := map_zero _
      rw [hz1]
      exact hz2
    -- The restricted section, transported to `V`, vanishes by base-change density.
    have key : ∀ t : Γ((Scheme.Modules.pullback a').obj i₂.ker.sheaf, V),
        i₁.app V (Scheme.Modules.Hom.app μ V t) = 0 := by
      intro t
      induction t using IsTensorProduct.inductionOn hBC with
      | add x y hx hy =>
          have h1 : Scheme.Modules.Hom.app μ ↑V (x + y) =
              Scheme.Modules.Hom.app μ ↑V x + Scheme.Modules.Hom.app μ ↑V y := map_add _ _ _
          have h2 : i₁.app ↑V (Scheme.Modules.Hom.app μ ↑V x + Scheme.Modules.Hom.app μ ↑V y) =
              i₁.app ↑V (Scheme.Modules.Hom.app μ ↑V x) +
                i₁.app ↑V (Scheme.Modules.Hom.app μ ↑V y) := map_add _ _ _
          rw [h1, h2, hx, hy, add_zero]
      | tmul r s₀ =>
          set t₀ : Γ(T₁', ↑V) := Scheme.Modules.Hom.app μ ↑V (φ s₀) with ht₀def
          have h1 : Scheme.Modules.Hom.app μ ↑V (r • φ s₀) = r * t₀ := by
            first
            | exact Scheme.Modules.Hom.app_smul μ r (φ s₀)
            | rw [Scheme.Modules.Hom.app_smul]; rfl
          have h2 : (i₁.app ↑V) (r * t₀) =
              (i₁.app ↑V) r * (i₁.app ↑V) t₀ := map_mul _ _ _
          show (i₁.app ↑V) (Scheme.Modules.Hom.app μ ↑V (r • φ s₀)) = 0
          rw [h1, h2, ht₀def, hgen s₀, mul_zero]
    have hcompat : Scheme.Modules.Hom.app μ ↑V
          (((Scheme.Modules.pullback a').obj i₂.ker.sheaf).val.map iVU.op s) =
        (SheafOfModules.unit T₁'.ringCatSheaf).val.map iVU.op (Scheme.Modules.Hom.app μ U s) :=
      PresheafOfModules.naturality_apply μ.val iVU.op s
    have h2 := key (((Scheme.Modules.pullback a').obj i₂.ker.sheaf).val.map iVU.op s)
    rw [hcompat] at h2
    exact h2
  refine ⟨i₁.ker.sheafLift μ hμ, ?_⟩
  rw [AlgebraicGeometry.Scheme.IdealSheafData.sheafLift_ι]
  exact (i₂.ker.pullbackSheafHom_sheafι a').symm

/-- The chart maps of two squares related by a morphism of squares commute: the chart
map of the smaller square followed by the larger chart map equals the larger chart map
followed by the smaller one on the second projection. -/
theorem inverseImageSquareMap_comp_chartMap {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {W W' : (inverseImageSquareCategory X₁ X₂ c).1} (β : W' ⟶ W) :
    AlgSpace.ofScheme.preimage
        (W'.obj.left.chart.inv ≫
          β.hom.left.hom.φ ≫
          W.obj.left.chart.hom) ≫
      AlgSpace.ofScheme.preimage
        (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom) =
    AlgSpace.ofScheme.preimage
        (W'.obj.left.chart.inv ≫ W'.obj.hom ≫ W'.obj.right.chart.hom) ≫
      AlgSpace.ofScheme.preimage
        (W'.obj.right.chart.inv ≫
          β.hom.right.hom.φ ≫
          W.obj.right.chart.hom) := by
  apply AlgSpace.ofScheme.map_injective
  rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
    Functor.map_preimage, Functor.map_preimage]
  have hw : β.hom.left.hom.φ ≫ W.obj.hom =
      W'.obj.hom ≫ β.hom.right.hom.φ := β.hom.w
  calc
    (W'.obj.left.chart.inv ≫
          β.hom.left.hom.φ ≫
          W.obj.left.chart.hom) ≫
        (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom)
      = W'.obj.left.chart.inv ≫
          β.hom.left.hom.φ ≫
          (W.obj.left.chart.hom ≫ W.obj.left.chart.inv) ≫
          W.obj.hom ≫ W.obj.right.chart.hom := by
        simp only [Category.assoc]
    _ = W'.obj.left.chart.inv ≫
          β.hom.left.hom.φ ≫
          W.obj.hom ≫ W.obj.right.chart.hom := by
        rw [W.obj.left.chart.hom_inv_id, Category.id_comp]
    _ = W'.obj.left.chart.inv ≫
          (W'.obj.hom ≫ β.hom.right.hom.φ) ≫
          W.obj.right.chart.hom := by
        simpa only [Category.assoc] using congrArg
          (fun f : W'.obj.left.object.V ⟶ W.obj.right.object.V =>
            W'.obj.left.chart.inv ≫ f ≫ W.obj.right.chart.hom) hw
    _ = W'.obj.left.chart.inv ≫ W'.obj.hom ≫
          (W'.obj.right.chart.hom ≫ W'.obj.right.chart.inv) ≫
          β.hom.right.hom.φ ≫
          W.obj.right.chart.hom := by
        rw [W'.obj.right.chart.hom_inv_id, Category.id_comp]
        simp only [Category.assoc]
    _ = (W'.obj.left.chart.inv ≫ W'.obj.hom ≫ W'.obj.right.chart.hom) ≫
          (W'.obj.right.chart.inv ≫
            β.hom.right.hom.φ ≫
            W.obj.right.chart.hom) := by
        simp only [Category.assoc]


/-- Transport of a morphism between pullbacks along an endomorphism equal to the
identity leaves the morphism unchanged. -/
theorem pullback_conj_id_eq {V Y T : Scheme.{u}} (a : V ⟶ Y) (p : V ⟶ T)
    (M : Y.Modules) (N : T.Modules)
    (φ : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback p).obj N)
    (v : V ⟶ V) (hv : v = 𝟙 V)
    (ha : v ≫ a = a) (hp : v ≫ p = p) :
    (Scheme.Modules.pullbackCongr ha).inv.app M ≫
      (Scheme.Modules.pullbackComp v a).inv.app M ≫
      (Scheme.Modules.pullback v).map φ ≫
      (Scheme.Modules.pullbackComp v p).hom.app N ≫
      (Scheme.Modules.pullbackCongr hp).hom.app N = φ := by
  subst v
  simpa using pullback_id_conj_eq a p M N φ

/-- Evaluating a coefficient section at the identity chart is its chart identification
applied to the section. -/
theorem coefficientChartEquiv_eval_id {T T' B Y : Scheme.{u}} (i : T ⟶ T') (b' : T' ⟶ B)
    (q : Y ⟶ B) {X : AlgSpace.{u}} (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (J : T.Modules) (hJ : J.IsQuasicoherent) (A : Charts X)
    (D : (coefficientSheaf q (i ≫ b') J hJ X
      (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf).val.obj (op A))
    (x : (quasiCoherentPullback X Y f (HodgeAtoms.schemeDifferentialPair q).1
      (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)).val.obj (op A)) :
    let OS : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let Ω₂ := quasiCoherentPullback X Y f (HodgeAtoms.schemeDifferentialPair q).1
      (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let M₂ := quasiCoherentPullback X T π J hJ
    ((SheafOfModules.ihomObjEquiv (R := OS) Ω₂ M₂ A D).val.app
        (op (Over.mk (𝟙 A))) x).down =
      (coefficientChartEquiv q (i ≫ b') J hJ X
        (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A D).app ⊤ x.down := by
  intro OS Ω₂ M₂
  obtain ⟨hΩ, hJ', heval⟩ := coefficientChartEquiv_eval q (i ≫ b') J hJ X
    (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A D (𝟙 A)
  have hphi : ((𝟙 A : A ⟶ A)).hom.φ = 𝟙 A.object.V := rfl
  let a := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
  let p := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
  have hv : AlgSpace.ofScheme.preimage
      (A.chart.inv ≫ ((𝟙 A : A ⟶ A)).hom.φ ≫ A.chart.hom) = 𝟙 A.U := by
    rw [hphi, Category.id_comp, A.chart.inv_hom_id, Functor.preimage_id]
  have hid := pullback_conj_id_eq a p (HodgeAtoms.schemeDifferentialPair q).1 J
    (coefficientChartEquiv q (i ≫ b') J hJ X
      (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A D)
    (AlgSpace.ofScheme.preimage
      (A.chart.inv ≫ ((𝟙 A : A ⟶ A)).hom.φ ≫ A.chart.hom)) hv hΩ hJ'
  exact (heval x).trans (congrArg
    (fun m : (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback p).obj J => m.app ⊤ x.down) hid)

noncomputable def obstructionCompatiblePsi
    {S Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    (q : Y ⟶ S)
    (i₁ : T₁ ⟶ T₁') (b₁ : T₁' ⟶ S)
    (i₂ : T₂ ⟶ T₂') (b₂ : T₂' ⟶ S)
    (a : T₁ ⟶ T₂)
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcf : c ≫ f₂ = f₁)
    (J₂ : T₂.Modules) (hJ₂ : J₂.IsQuasicoherent)
    (J₁ : T₁.Modules) (hJ₁ : J₁.IsQuasicoherent)
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (W : (inverseImageSquareCategory X₁ X₂ c).1)
    (D₂ : ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.obj (op (squareRightChart c W))) :
    ((Scheme.Modules.pullback (chartBaseLeft c W f₁)).obj
        (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback (chartBaseLeft c W π₁)).obj J₁) :=
  let Ω := (HodgeAtoms.schemeDifferentialPair q).1
  (Scheme.Modules.pullbackCongr
      ((schemeChartToBase_square_comp_y c W f₂).trans (by rw [hcf]))).inv.app Ω ≫
    (Scheme.Modules.pullbackComp (squareChartMap c W) (chartBaseRight c W f₂)).inv.app Ω ≫
    (Scheme.Modules.pullback (squareChartMap c W)).map
      ((coefficientChartMap q (i₂ ≫ b₂) J₂ hJ₂
        (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ (squareRightChart c W)) D₂) ≫
    (Scheme.Modules.pullbackComp (squareChartMap c W) (chartBaseRight c W π₂)).hom.app J₂ ≫
    (Scheme.Modules.pullbackCongr
      (schemeChartToBase_square_comp_t c W π₁ π₂ a hcπ)).hom.app J₂ ≫
    (Scheme.Modules.pullbackComp (chartBaseLeft c W π₁) a).inv.app J₂ ≫
    (Scheme.Modules.pullback (chartBaseLeft c W π₁)).map mm

theorem obstructionCompatiblePsi_def

    {S Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    (q : Y ⟶ S)
    (i₁ : T₁ ⟶ T₁') (b₁ : T₁' ⟶ S)
    (i₂ : T₂ ⟶ T₂') (b₂ : T₂' ⟶ S)
    (a : T₁ ⟶ T₂)
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcf : c ≫ f₂ = f₁)
    (J₂ : T₂.Modules) (hJ₂ : J₂.IsQuasicoherent)
    (J₁ : T₁.Modules) (hJ₁ : J₁.IsQuasicoherent)
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (W : (inverseImageSquareCategory X₁ X₂ c).1)
    (D₂ : ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.obj (op (squareRightChart c W))) :
    obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) (W := W) (D₂ := D₂) =
        let Ω := (HodgeAtoms.schemeDifferentialPair q).1
        (Scheme.Modules.pullbackCongr
            ((schemeChartToBase_square_comp_y c W f₂).trans (by rw [hcf]))).inv.app Ω ≫
          (Scheme.Modules.pullbackComp (squareChartMap c W) (chartBaseRight c W f₂)).inv.app Ω ≫
          (Scheme.Modules.pullback (squareChartMap c W)).map
            ((coefficientChartMap q (i₂ ≫ b₂) J₂ hJ₂
              (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ (squareRightChart c W)) D₂) ≫
          (Scheme.Modules.pullbackComp (squareChartMap c W) (chartBaseRight c W π₂)).hom.app J₂ ≫
          (Scheme.Modules.pullbackCongr
            (schemeChartToBase_square_comp_t c W π₁ π₂ a hcπ)).hom.app J₂ ≫
          (Scheme.Modules.pullbackComp (chartBaseLeft c W π₁) a).inv.app J₂ ≫
          (Scheme.Modules.pullback (chartBaseLeft c W π₁)).map mm := by
  rfl

noncomputable def obstructionCompatibleThetaComp
    {S Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    (q : Y ⟶ S)
    (i₁ : T₁ ⟶ T₁') (b₁ : T₁' ⟶ S)
    (i₂ : T₂ ⟶ T₂') (b₂ : T₂' ⟶ S)
    (a : T₁ ⟶ T₂)
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcf : c ≫ f₂ = f₁)
    (J₂ : T₂.Modules) (hJ₂ : J₂.IsQuasicoherent)
    (J₁ : T₁.Modules) (hJ₁ : J₁.IsQuasicoherent)
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (W : (inverseImageSquareCategory X₁ X₂ c).1)
    (D₂ : ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.obj (op W.obj.right)) :
    ((SheafOfModules.toSheaf (O X₁)).obj (coefficientSheaf q (i₁ ≫ b₁) J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁)).obj.obj (op W.obj.left) :=
  (coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁ W.obj.left).symm (obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D₂)
theorem obstructionCompatibleThetaComp_def

    {S Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    (q : Y ⟶ S)
    (i₁ : T₁ ⟶ T₁') (b₁ : T₁' ⟶ S)
    (i₂ : T₂ ⟶ T₂') (b₂ : T₂' ⟶ S)
    (a : T₁ ⟶ T₂)
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcf : c ≫ f₂ = f₁)
    (J₂ : T₂.Modules) (hJ₂ : J₂.IsQuasicoherent)
    (J₁ : T₁.Modules) (hJ₁ : J₁.IsQuasicoherent)
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (W : (inverseImageSquareCategory X₁ X₂ c).1)
    (D₂ : ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.obj (op W.obj.right)) :
    obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) (W := W) (D₂ := D₂) =
      (coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁ W.obj.left).symm (obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D₂) := by
  rfl


theorem obstructionCompatiblePsi_add
    {S Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    (q : Y ⟶ S)
    (i₁ : T₁ ⟶ T₁') (b₁ : T₁' ⟶ S)
    (i₂ : T₂ ⟶ T₂') (b₂ : T₂' ⟶ S)
    (a : T₁ ⟶ T₂)
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcf : c ≫ f₂ = f₁)
    (J₂ : T₂.Modules) (hJ₂ : J₂.IsQuasicoherent)
    (J₁ : T₁.Modules) (hJ₁ : J₁.IsQuasicoherent)
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (W : (inverseImageSquareCategory X₁ X₂ c).1)
    (D E : ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.obj (op W.obj.right)) :
    obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W (D + E) =
      obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D +
        obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W E := by
  let sW := AlgSpace.ofScheme.preimage
    (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom)
  let y₁W := schemeChartToBase W.obj.left (algebraicSpaceStackMap f₁)
  let y₂W := schemeChartToBase W.obj.right (algebraicSpaceStackMap f₂)
  let t₁W := schemeChartToBase W.obj.left (algebraicSpaceStackMap π₁)
  let t₂W := schemeChartToBase W.obj.right (algebraicSpaceStackMap π₂)
  let hey : sW ≫ y₂W = y₁W :=
    (schemeChartToBase_square_comp_y c W f₂).trans (by rw [hcf])
  let het : sW ≫ t₂W = t₁W ≫ a :=
    schemeChartToBase_square_comp_t c W π₁ π₂ a hcπ
  let Ω := (HodgeAtoms.schemeDifferentialPair q).1
  let pre := (Scheme.Modules.pullbackCongr hey).inv.app Ω ≫
    (Scheme.Modules.pullbackComp sW y₂W).inv.app Ω
  let post := (Scheme.Modules.pullbackComp sW t₂W).hom.app J₂ ≫
    (Scheme.Modules.pullbackCongr het).hom.app J₂ ≫
    (Scheme.Modules.pullbackComp t₁W a).inv.app J₂ ≫
    (Scheme.Modules.pullback t₁W).map mm
  have hdef : ∀ F : ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.obj (op W.obj.right),
      obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W F =
        pre ≫ (Scheme.Modules.pullback sW).map ((coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) F) ≫ post := by
    intro F
    rfl
  have hE : (coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) (D + E) = (coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) D + (coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) E := map_add _ D E
  have h2 : (Scheme.Modules.pullback sW).map ((coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) (D + E)) =
      (Scheme.Modules.pullback sW).map ((coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) D) +
        (Scheme.Modules.pullback sW).map ((coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) E) := by
    rw [hE]
    exact CategoryTheory.Functor.map_add (Scheme.Modules.pullback sW)
  calc
    obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W (D + E)
      = pre ≫ (Scheme.Modules.pullback sW).map ((coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) (D + E)) ≫ post :=
        hdef (D + E)
    _ = pre ≫ (Scheme.Modules.pullback sW).map ((coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) D) ≫ post +
          pre ≫ (Scheme.Modules.pullback sW).map ((coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) E) ≫ post := by
        exact (congrArg (fun m => pre ≫ m ≫ post) h2).trans (pre_post_add pre post _ _)
    _ = obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D +
          obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W E := by
        rw [hdef D, hdef E]

theorem obstructionCompatibleThetaComp_add
    {S Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    (q : Y ⟶ S)
    (i₁ : T₁ ⟶ T₁') (b₁ : T₁' ⟶ S)
    (i₂ : T₂ ⟶ T₂') (b₂ : T₂' ⟶ S)
    (a : T₁ ⟶ T₂)
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcf : c ≫ f₂ = f₁)
    (J₂ : T₂.Modules) (hJ₂ : J₂.IsQuasicoherent)
    (J₁ : T₁.Modules) (hJ₁ : J₁.IsQuasicoherent)
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (W : (inverseImageSquareCategory X₁ X₂ c).1)
    (D E : ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.obj (op W.obj.right)) :
    obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W (D + E) =
      obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D +
        obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W E := by
  dsimp only [obstructionCompatibleThetaComp]
  rw [obstructionCompatiblePsi_add (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D E]
  exact map_add _ _ _


end HodgeAtoms.Stack
