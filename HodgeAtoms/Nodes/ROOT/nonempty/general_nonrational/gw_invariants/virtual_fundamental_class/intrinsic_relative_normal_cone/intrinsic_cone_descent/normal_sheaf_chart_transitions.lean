module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model_public.NormalSheafChartChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTransitionModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport.NormalChartEquivariantTransitionFactorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_cotangent_transition

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

/- The composition cell of represented stacks, written as in the normal-sheaf local model. -/
set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map f) (yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))

/- The map of relative spectra over `h` given by a module map `h^* E ⟶ E'`. -/
set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Chart changes act on the chart quotients by the maps induced on conormal and cotangent
sheaves, compatibly with the identifications of the chart quotients with the normal stack. -/
@[blueprint "normal_sheaf_chart_transitions"]
structure CotangentNormalSheafCharts.HasChartTransitions
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) : Prop where
  transition :
    let E (c : RelativeConeEmbeddingChart p) : QuasicoherentSheaf c.U :=
      ⟨(@Scheme.Hom.conormal _ _ c.i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj, model.conormalQC c⟩
    let d (c : RelativeConeEmbeddingChart p) : E c ⟶ model.cotangent c := ⟨model.differential c⟩
    ∃ hQ : ∀ c, model.quotient c = conormalTranslationQuotient (d c),
    ∀ {c' c : RelativeConeEmbeddingChart p} (k : NormalSheafChartChange p mapComp c' c),
      ∃ (dG : (Scheme.Modules.pullback k.ambient.chartMap).obj (model.cotangent c).obj ⟶
          (model.cotangent c').obj)
        (g : (model.quotient c').X.toSchPseudofunctor ⟶ (model.quotient c).X.toSchPseudofunctor)
        (route : EquivariantMorphism (model.quotientAction c')
          (model.action.pullback c'.toSource (schemeStackMap (model.ground c'))
            (model.baseOver c'))),
        let coneMap := specMap k.ambient.chartMap (E c) (E c')
          (@conormalSquareMap _ _ _ _ c.i c'.i k.ambient.chartMap k.ambient.ambientMap
            c.isClosedImmersion c'.isClosedImmersion k.ambient.commutingSquare)
        let tangentMap := specMap k.ambient.chartMap (model.cotangent c) (model.cotangent c') dG
        IsInducedCotangentTransition model.targetAlgebraic model.targetAtlas c.i c'.i
          k.ambient.chartMap k.ambient.ambientMap c.toTarget c'.toTarget c.smooth c'.smooth
          k.ambient.overTarget k.ambient.commutingSquare
          (model.cotangent c).obj (model.cotangent c').obj dG ∧
        Nonempty (model.atlas c' ≫ g ≅ schemeStackMap coneMap ≫ model.atlas c) ∧
        Nonempty (conormalQuotientTransitionModel (d c) (d c') k.ambient.chartMap
          tangentMap coneMap (hQ c' ▸ (hQ c ▸ g))) ∧
        Nonempty (NormalChartEquivariantTransitionFactorization model.action
          c.toSource c'.toSource (schemeStackMap k.ambient.chartMap)
          (schemeStackMap (model.ground c)) (schemeStackMap (model.ground c'))
          (model.baseOver c) (model.baseOver c') k.sourceCell
          (model.quotientAction c) (model.quotientAction c') (model.equivariant c) g route) ∧
        Nonempty (EquivariantIso route (model.equivariant c')) ∧
        Nonempty ((model.equivariant c').φ ≫ normalFibreRestriction model.projection
          c.toSource c'.toSource k.ambient.chartMap k.sourceCell.symm ≅
          g ≫ (model.equivariant c).φ)

end HodgeAtoms.Stack
