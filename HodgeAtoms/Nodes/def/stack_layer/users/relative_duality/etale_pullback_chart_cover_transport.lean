module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_covering_for_fu
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A section pair of the section-pair sheaf of a chart `V` of `X` over a chart `W` of `X'`
lifts to a section over `W` of the inverse image along the induced étale geometric morphism
of `g` of the sheafified representable presheaf of `V`. -/
@[blueprint "induced_etale_chart_cover_transport"]
theorem inducedEtaleChartCoverTransport {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (x : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    Nonempty (((inducedEtaleGeometricMorphism g hX hX').L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op W)) :=
  ⟨(@inverse_image_sheafified_representable
      (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) _ _
      (etaleTopology X.toSchPseudofunctor) (etaleTopology X'.toSchPseudofunctor)
      (sectionPairFunctor g hX hX')
      (etaleSite_hasPullbacks X.toSchPseudofunctor)
      (sectionPairFunctor_preservesPullbacks g hX hX')
      (sectionPairCoveringForFu g hX hX') V).inv.hom.app (op W) x⟩

end HodgeAtoms.Stack
