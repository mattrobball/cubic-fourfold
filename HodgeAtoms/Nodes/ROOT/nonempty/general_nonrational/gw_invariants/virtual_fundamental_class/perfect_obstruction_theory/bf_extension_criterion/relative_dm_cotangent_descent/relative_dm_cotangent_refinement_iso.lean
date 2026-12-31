module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pullback_conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

set_option backward.isDefEq.respectTransparency false in
/-- Changing presentations by a flat refinement whose source chart is étale over the
Cartesian chart base change induces an isomorphism. -/
@[blueprint "relative_dm_cotangent_refinement_iso"]
theorem relativeDmCotangentRefinement_isIso
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {A B : RelativeDmCotangentPresentation f}
    (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := S)
      A B (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
      ((Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
        (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm))
    (hEtale : AlgebraicGeometry.Etale
      (pullback.lift P.sourceMap B.chartMap P.chartsComm))
    [AlgebraicGeometry.Flat P.baseMap]
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [derived : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))] :
    IsIso (@RelativeDmCotangentPresentationMap.cotangentMap X S X S
      f f A B _ _ _ P hX hX hS hS derived derived) := by
  let models (a : SmoothAtlas X.toSchPseudofunctor) :=
    relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a
  let ring (a : SmoothAtlas X.toSchPseudofunctor) := ringCatSheaf
    (SimplicialSpaceEtaleSite.structureSheaf
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
          (𝟙 X.toSchPseudofunctor) a.map)
        (fun n => (models a n).1.1) (fun n => (models a n).1.2)))
  letI := derivedSheafLocallySmall (ring A.source)
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ring A.source)) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (ring A.source)) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} (ring A.source))))
  letI := derivedSheafLocallySmall (ring B.source)
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ring B.source)) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (ring B.source)) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} (ring B.source))))
  rw [RelativeDmCotangentPresentationMap.cotangentMap_def]
  refine (@ringedToposCotangentDescendedMap_isIso_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_).mpr ?_
  · exact relativeDmCotangentPullback_reflectsIsomorphisms hX B.source
  · convert relativeDmCotangentDescent_counit_isIso A hX hS using 3
  · convert relativeDmCotangentDescent_counit_isIso B hX hS using 3
  · exact relativeDmCotangentRefinement_baseChange_isIso P hEtale hX hS

end HodgeAtoms.Stack
