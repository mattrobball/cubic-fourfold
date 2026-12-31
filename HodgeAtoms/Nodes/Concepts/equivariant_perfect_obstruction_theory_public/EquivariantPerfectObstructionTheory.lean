module

public meta import HodgeAtoms.Blueprint.Attr


public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothAtlasDerivedRestriction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Topology.Sheaves.Flasque
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

section ObstructionTheory

set_option quotPrecheck false
local notation "OnBase" Z:max => StackOver.ofSlice (Z).val (Z).property.1 (Z).property.2

variable {S : Scheme.{u}} (K : Grp (Over S))
variable [hAffine : IsAffineHom K.X.hom] [hSmooth : Smooth K.X.hom]
variable [hLFP : LocallyOfFinitePresentation K.X.hom]
variable (X Y : FppfSliceStack S)
variable (AX : CoherentGroupPresheafAction (yonedaGrp.obj K) X.val)
variable (AY : CoherentGroupPresheafAction (yonedaGrp.obj K) Y.val)
variable (α : AX.action ⟶ AY.action)
variable (QX : CoherentStackActionQuotient AX) (QY : CoherentStackActionQuotient AY)
variable (hX : IsDeligneMumford (OnBase X).X) (hY : IsDeligneMumford (OnBase Y).X)
variable [hDerived : HasDerivedCategory.{u + 1} (DifferentialStackModules (OnBase X).X)]

local notation "pX" => (coherentStackQuotientAtlas K QX).left
local notation "geom" => coherentStackQuotientDiagram K QX QY α hX hY
local notation "res" => smoothAtlasDerivedRestriction (X := (OnBase X).X)
  (Q := (OnBase QX.stack).X) pX (geom).2.2.1 hX






end ObstructionTheory

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}

/-- A globally presented full DM obstruction morphism with a linearization of
its presenting bundles and the equivariance equation on the action product. -/
@[blueprint "def.equivariant_perfect_obstruction_theory"]
structure EquivariantPerfectObstructionTheory
    (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
    (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X) (hFlat : Flat G.hom) where
  underlying : RelativePerfectObstructionTheory f hX hY
  linearization : EquivariantTwoTermLinearization S G hX actX
    (DerivedCategory.Q.obj underlying.resolution) underlying.twoTermPresentation hGX
  sourceDescent : EquivariantActionGroupoidDescent S G hX actX
    (DerivedCategory.Q.obj underlying.resolution) hGX (smallEtaleHasDerivedCategory _)
    linearization.hTriple (smallEtaleHasDerivedCategory _)
  presentationSquare : linearization.PresentationSquare S G hX
    (smallEtaleHasDerivedCategory _) sourceDescent
  equivariant : ∀ B : RelativeDmCotangentPresentation m.onProduct,
    IsEquivariantDerivedHom (G := G) hX actX sourceDescent
      (dmCotangentActionDescent m hX hY hGX hGY underlying.presentation B hFlat
        linearization.hTriple) underlying.morphism




end HodgeAtoms
