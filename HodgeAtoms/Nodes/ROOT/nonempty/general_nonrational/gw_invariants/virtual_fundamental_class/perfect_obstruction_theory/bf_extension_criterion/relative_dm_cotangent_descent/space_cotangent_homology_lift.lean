module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Cotangent.Spaces.CotangentComplex
public import StacksFrontier.Cotangent.Spaces.ModelCotangentDerivedCoherent
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UniverseLiftFunctor
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulesAbelian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.space_cotangent_homology_lift.restriction_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.space_cotangent_homology_lift.restriction_universe_lift
import StacksFrontier.Cotangent.SheavesOfRings.PointStalkBaseChangeMap
import StacksFrontier.Cotangent.Spaces.ModelCotangentAffineBase

public section

namespace HodgeAtoms.Stack

open CategoryTheory

universe u

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

section Model

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : AlgebraicGeometry.Scheme.{u}}
  {hS : B.Contains S} {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
  {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
  (f : X ⟶ Stacks.AlgebraicGeometry.schemeSpace T)

/-- The cotangent complex on the model is the cotangent complex of the restriction to the model of
the inverse image structure map. -/
private theorem nonempty_model_cotangentComplex_iso :
    Nonempty ((Stacks.AlgebraicGeometry.Space.modelRingedToposHom f).cotangentComplex ≅
      Stacks.CategoryTheory.Sheaf.cotangentComplex.{u, u, u}
        (Stacks.AlgebraicGeometry.Space.modelTopos X).J
        ((Stacks.AlgebraicGeometry.Space.modelRingRestriction (X := X)).map
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).fSharpInverseImage)) := by
  have hsq : (Stacks.AlgebraicGeometry.Space.modelRingedToposHom f).fSharpInverseImage ≫ 𝟙 _ =
      (Stacks.AlgebraicGeometry.Space.modelInverseImageRingIso f).hom.app _ ≫
        (Stacks.AlgebraicGeometry.Space.modelRingRestriction (X := X)).map
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).fSharpInverseImage := by
    rw [Category.comp_id]
    exact Stacks.AlgebraicGeometry.Space.modelRingedToposHom_fSharpInverseImage_eq f
  exact ⟨Stacks.CategoryTheory.Sheaf.squareCotangentComplexIso.{u, u, u}
      (J := (Stacks.AlgebraicGeometry.Space.modelTopos X).J) hsq ≪≫
    Stacks.SheafOfModules.restrictScalarsIdComplexIso _ (CategoryTheory.Functor.map_id _ _) _⟩

/-- Restricted to the model, the homology of the cotangent complex on the small étale site is the
universe lift of the homology of the cotangent complex on the model. -/
private theorem nonempty_restriction_homology_iso (i : ℤ) :
    Nonempty ((Stacks.Sheaves.ToposPullback.restrictionModules
        (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
        (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquiv B S hS X).inverse
        (Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B S hS X))).obj
        ((Stacks.AlgebraicGeometry.Space.cotangentComplex B S hS f).homology i) ≅
      (Stacks.CategoryTheory.Sheaf.liftTargetModules.{u, u, u, u + 1}
        (Stacks.AlgebraicGeometry.Space.modelTopos X).J
        (Stacks.AlgebraicGeometry.Space.modelTopos X).O).obj
        ((Stacks.AlgebraicGeometry.Space.modelRingedToposHom f).cotangentComplex.homology i)) := by
  have := Stacks.AlgebraicGeometry.Space.hasSheafify_smallEtaleRingedTopos B S hS X
  have := Stacks.AlgebraicGeometry.Space.wEqualsLocallyBijective_smallEtaleRingedTopos B S hS X
  obtain ⟨h₁⟩ := nonempty_restriction_cotangentComplex_homology_iso
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquiv B S hS X)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f).fSharpInverseImage i
  obtain ⟨h₂⟩ := nonempty_model_cotangentComplex_iso f
  exact ⟨h₁ ≪≫ (Stacks.CategoryTheory.Sheaf.liftTargetModules.{u, u, u, u + 1}
    (Stacks.AlgebraicGeometry.Space.modelTopos X).J
    (Stacks.AlgebraicGeometry.Space.modelTopos X).O).mapIso
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i).mapIso h₂.symm)⟩

/-- Restricted to the model, the universe lift of the homology of the cotangent complex carried back
from the model is the universe lift of the homology on the model. -/
private theorem nonempty_restriction_lift_homology_iso (i : ℤ) :
    Nonempty ((Stacks.Sheaves.ToposPullback.restrictionModules
        (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
        (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquiv B S hS X).inverse
        (Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B S hS X))).obj
        ((Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property)).obj
          ((Stacks.AlgebraicGeometry.Space.spaceCotangentComplex f).homology i)) ≅
      (Stacks.CategoryTheory.Sheaf.liftTargetModules.{u, u, u, u + 1}
        (Stacks.AlgebraicGeometry.Space.modelTopos X).J
        (Stacks.AlgebraicGeometry.Space.modelTopos X).O).obj
        ((Stacks.AlgebraicGeometry.Space.modelRingedToposHom f).cotangentComplex.homology i)) := by
  let E := Stacks.AlgebraicGeometry.Space.modelModulesEquiv B S hS X
  have hE : E.functor.Additive :=
    Stacks.AlgebraicGeometry.Space.modelModulesEquiv_functor_additive B S hS
  have hc : (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquiv B S hS X).inverse.IsContinuous
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) := inferInstance
  obtain ⟨h₁⟩ := @nonempty_restriction_liftModule_iso _ _
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquiv B S hS X).inverse hc
    ((Stacks.AlgebraicGeometry.Space.spaceCotangentComplex f).homology i)
  obtain ⟨h₂⟩ := nonempty_mapHomologicalComplex_homology_iso E.inverse
    (Stacks.AlgebraicGeometry.Space.modelRingedToposHom f).cotangentComplex i
  exact ⟨h₁ ≪≫ (Stacks.CategoryTheory.Sheaf.liftTargetModules.{u, u, u, u + 1}
    (Stacks.AlgebraicGeometry.Space.modelTopos X).J
    (Stacks.AlgebraicGeometry.Space.modelTopos X).O).mapIso
      (E.functor.mapIso h₂ ≪≫ E.counitIso.app _)⟩

end Model

/-- For a morphism `f : X ⟶ T` from an algebraic space to a scheme of the big fppf site, the
homology sheaves of the cotangent complex of `f` on the small etale site of `X` (sections lifted
to the universe of the site) are the universe lifts of the homology sheaves of the cotangent
complex formed on the small model and carried back to `X`. -/
@[blueprint "space_cotangent_homology_lift"]
theorem spaceCotangentComplex_homology_liftIso
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : AlgebraicGeometry.Scheme.{u}}
    {hS : B.Contains S} {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (f : X ⟶ Stacks.AlgebraicGeometry.schemeSpace T) (i : ℤ) :
    Nonempty ((Stacks.AlgebraicGeometry.Space.cotangentComplex B S hS f).homology i ≅
      (Stacks.SheafOfModules.CoherentLift.liftModuleFunctor
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property)).obj
        ((Stacks.AlgebraicGeometry.Space.spaceCotangentComplex f).homology i)) := by
  have hr := restrictionModules_isEquivalence
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquiv B S hS X)
    (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift B S hS X))
  obtain ⟨h₁⟩ := nonempty_restriction_homology_iso f i
  obtain ⟨h₂⟩ := nonempty_restriction_lift_homology_iso f i
  exact ⟨(Stacks.Sheaves.ToposPullback.restrictionModules _ _ _ _).preimageIso (h₁ ≪≫ h₂.symm)⟩

end HodgeAtoms.Stack
