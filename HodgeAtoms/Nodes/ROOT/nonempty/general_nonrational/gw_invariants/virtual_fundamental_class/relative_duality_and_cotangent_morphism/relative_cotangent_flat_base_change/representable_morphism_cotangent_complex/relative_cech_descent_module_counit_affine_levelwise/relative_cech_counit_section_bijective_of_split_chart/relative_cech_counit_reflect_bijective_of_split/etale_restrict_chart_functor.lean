module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- Restriction of modules from the small étale site of a Deligne–Mumford stack `X` to the
small étale site of the algebraic space underlying a chart `W` over `X`, along the induced
étale ringed-topos morphism of the chart morphism. -/
@[blueprint "etale_restrict_chart_functor"]
noncomputable def restrictChartFunctor {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⥤
      SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace W.V).toSchPseudofunctor)) :=
  Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (ofAlgSpace W.V).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism W.v hX (algebraicSpace_isDeligneMumford W.V))

end HodgeAtoms.Stack
