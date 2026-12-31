module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_data
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_modules
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly.api
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.big_flat_reindex
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_ring.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {X : StackOver S} (Z W : MarkedConeSlice X)

set_option quotPrecheck false
local notation "Y(" Z ")" => (StackOver.ofSlice (MarkedConeSlice.F Z)
    (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z)).X
local notation "ev(" Z ")" =>
  (show InducedCategory (AlgebraicSpaceEtaleObject (sliceExtension (MarkedConeSlice.F Z)))
    (fun A : SchemeChartEtaleObjectData (sliceExtension (MarkedConeSlice.F Z)) => A.object) ⥤
      (sliceExtension (MarkedConeSlice.F Z)).CoGrothendieck from
    { obj := (schemeChartToBigFlatPrefunctor (sliceExtension (MarkedConeSlice.F Z))).obj
      map := (schemeChartToBigFlatPrefunctor (sliceExtension (MarkedConeSlice.F Z))).map
      map_id := (schemeChartToBigFlatFunctorial (MarkedConeSlice.F Z)).1
      map_comp := (schemeChartToBigFlatFunctorial (MarkedConeSlice.F Z)).2 })
local notation "Charts(" Z ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject (Y(Z)).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (Y(Z)).toSchPseudofunctor => A.object)

attribute [local instance] CategoryTheory.uliftCategory

attribute [local irreducible] sliceExtension

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing the big flat site carries the big flat point of every
scheme chart to the point of the postcomposed chart, naturally. -/
theorem markedChartReindex
    (g : StackInGroupoids.Hom Y(W) Y(Z)) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    :
    let F := etalePostcompFunctor (X := Y(Z)) (Y := Y(W)) g hg
    let G := Pseudofunctor.CoGrothendieck.map g
    ∃ c : ∀ A : Charts(W), (F.obj A.object).V ≅ Spaces.AlgSpace.ofScheme.obj A.U,
    (∀ A, HEq (c A) A.chart) ∧
    let T : Charts(W) → Charts(Z) := fun A => ⟨F.obj A.object,A.U,c A⟩
    ∃ L : Charts(W) ⥤ Charts(Z),
      (∀ A, L.obj A = T A) ∧
      L ⋙ inducedFunctor (fun A : SchemeChartEtaleObjectData (Y(Z)).toSchPseudofunctor =>
        A.object) = inducedFunctor (fun A : SchemeChartEtaleObjectData (Y(W)).toSchPseudofunctor =>
          A.object) ⋙ F ∧
      L ⋙ ev(Z) = ev(W) ⋙ G := by
  intro F G
  obtain ⟨c,hc,h,hm⟩ := markedSchemePostcomp (X := Y(Z)) (Y := Y(W)) g hg
  refine ⟨c,hc,?_⟩
  intro T
  let L : Charts(W) ⥤ Charts(Z) := {
    obj := T
    map := fun f => InducedCategory.homMk (F.map f.hom)
    map_id := fun A => InducedCategory.hom_ext (F.map_id A.object)
    map_comp := fun f g => InducedCategory.hom_ext (F.map_comp f.hom g.hom) }
  exact ⟨L,fun _ => rfl,rfl,CategoryTheory.Functor.ext h (fun _ _ f => hm f)⟩

end HodgeAtoms.Stack
