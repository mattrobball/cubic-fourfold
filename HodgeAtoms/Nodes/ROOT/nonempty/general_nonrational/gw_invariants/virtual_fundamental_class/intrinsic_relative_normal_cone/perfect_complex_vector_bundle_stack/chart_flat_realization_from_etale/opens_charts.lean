module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

/-- The objects of the small étale site of a scheme given by its opens. -/
abbrev opensEtaleObjects (W : Scheme.{u}) :
    W.Opens ⥤ AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor :=
  zariskiRestrictionSiteFunctor (schemeStack W).toSchPseudofunctor W
    ((schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))).object.v
    ((schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))).object.isEtale

variable {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) {W : Scheme.{u}}
  (w : StackInGroupoids.Hom (schemeStack W) X) (hw : IsRepresentableWith (HoldsViaSome @Etale) w)

/-- An étale chart whose algebraic space is a scheme, as an object of the small étale site. -/
abbrev schemeChartObject : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
  ⟨AlgSpace.ofScheme.obj W, w, hw⟩

/-- An étale chart whose algebraic space is a scheme, as a scheme chart. -/
abbrev schemeChart : SchemeCharts(X.toSchPseudofunctor) :=
  ⟨schemeChartObject w hw, W, Iso.refl _⟩

/-- The scheme charts of a stack given by the opens of a scheme chart. -/
abbrev opensCharts : W.Opens ⥤ SchemeCharts(X.toSchPseudofunctor) where
  obj U := ⟨((sliceChartFunctor hX (schemeChartObject w hw)).obj ((opensEtaleObjects W).obj U)).left,
    U.toScheme, Iso.refl _⟩
  map i := ⟨((sliceChartFunctor hX (schemeChartObject w hw)).map ((opensEtaleObjects W).map i)).left⟩
  map_id U := by
    apply InducedCategory.hom_ext
    exact congrArg CommaMorphism.left
      (((opensEtaleObjects W) ⋙ sliceChartFunctor hX (schemeChartObject w hw)).map_id U)
  map_comp i j := by
    apply InducedCategory.hom_ext
    exact congrArg CommaMorphism.left
      (((opensEtaleObjects W) ⋙ sliceChartFunctor hX (schemeChartObject w hw)).map_comp i j)

/-- The canonical arrow from the scheme chart of an open to the whole chart. -/
abbrev opensChartsArrow (U : W.Opens) :
    (opensCharts hX w hw).obj U ⟶ schemeChart w hw :=
  ⟨((sliceChartFunctor hX (schemeChartObject w hw)).obj ((opensEtaleObjects W).obj U)).hom⟩

/-- The canonical arrows are compatible with restriction to smaller opens. -/
theorem opensCharts_map_arrow {U V : W.Opens} (i : U ⟶ V) :
    (opensCharts hX w hw).map i ≫ opensChartsArrow hX w hw V = opensChartsArrow hX w hw U := by
  apply InducedCategory.hom_ext
  exact Over.w ((sliceChartFunctor hX (schemeChartObject w hw)).map ((opensEtaleObjects W).map i))

/-- The canonical arrow from the chart of an open lies over the inclusion of the open. -/
theorem opensChartsArrow_preimage (U : W.Opens) :
    AlgSpace.ofScheme.preimage (((opensCharts hX w hw).obj U).chart.inv ≫
      (opensChartsArrow hX w hw U).hom.φ ≫ (schemeChart w hw).chart.hom) = U.ι := by
  apply AlgSpace.ofScheme.map_injective
  rw [Functor.map_preimage]
  change 𝟙 _ ≫ sliceMap (V := AlgSpace.ofScheme.obj W) ((opensEtaleObjects W).obj U) ≫ 𝟙 _ = _
  rw [Category.comp_id, Category.id_comp]
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext T
  ext x
  exact Category.comp_id (Y := W) ((show T.unop ⟶ U.toScheme from x) ≫ U.ι)

/-- The arrow of charts attached to an inclusion of opens lies over that inclusion. -/
theorem opensCharts_map_preimage {U V : W.Opens} (i : U ⟶ V) :
    AlgSpace.ofScheme.preimage (((opensCharts hX w hw).obj U).chart.inv ≫
      ((opensCharts hX w hw).map i).hom.φ ≫ ((opensCharts hX w hw).obj V).chart.hom) =
      W.homOfLE i.le := by
  apply AlgSpace.ofScheme.map_injective
  rw [Functor.map_preimage]
  change 𝟙 _ ≫ AlgSpace.ofScheme.map (W.homOfLE i.le) ≫ 𝟙 _ = _
  exact (Category.id_comp _).trans (Category.comp_id _)

end HodgeAtoms.Stack
