module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_covering_for_fu
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- The section of the inverse image of the sheafified representable given by a section pair
is the value of the inverse of the representable inverse-image isomorphism at the pair. -/
theorem dmSectionPairPoint_eq {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((sectionPairFunctor i hX hF).obj W).obj.obj (op V)) :
    dmSectionPairPoint i hX hF a =
      ((@inverse_image_sheafified_representable _ _ _ _
        (etaleTopology X.toSchPseudofunctor) (etaleTopology F.toSchPseudofunctor)
        (sectionPairFunctor i hX hF)
        (etaleSite_hasPullbacks X.toSchPseudofunctor)
        (sectionPairFunctor_preservesPullbacks i hX hF)
        (sectionPairCoveringForFu i hX hF) W).inv).hom.app (op V) a := by
  simp only [dmSectionPairPoint]
  rfl

end HodgeAtoms

section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans


namespace HodgeAtoms

/-- Unfold `IsDmCartesianChart` to its underlying `IsTwoCartesianWithCell` predicate. -/
theorem IsDmCartesianChart.isTwoCartesianWithCell {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)}
    (hc : IsDmCartesianChart c) :
    IsTwoCartesianWithCell (F' := ofAlgSpace c.source.object.V)
      (X' := ofAlgSpace c.target.object.V) i c.target.object.v c.source.object.v
      (ofPresheafHom c.square.1.hom) c.square.2.symm :=
  hc

end HodgeAtoms

end
