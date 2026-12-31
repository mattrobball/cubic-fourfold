module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.projection_apply.api

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.atlas_vanishing

public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable {X B S : StackInGroupoids.{u}}
  {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
  (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
  (pG : RelativeDmCotangentPresentation g)
  (pF : RelativeDmCotangentPresentation (g.vcomp h))
  (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := B)
    pF pG (𝟙 X.toSchPseudofunctor) h
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp h)))


/-- For a smooth lift the correction projection becomes invertible after pullback and derived direct image. -/
theorem smoothPullbackToCotangentPullback_isIso
    (hlift : IsSmoothAtlasLift h pF.base pG.base P.baseMap P.baseComm) :
    IsIso (smoothPullbackToCotangentPullback hX hB hS pG pF P hlift) := by
  exact smoothProjection_of_vanishing hX hB hS pG pF P hlift
    (smoothAtlasCorrection_isZero h hB hS pF.base pG.base P.baseMap P.baseComm hlift
      hX pG.source (presentationCechMap hX hB pG))

end HodgeAtoms.Stack
