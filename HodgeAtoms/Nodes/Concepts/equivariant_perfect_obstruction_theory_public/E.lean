module

public meta import HodgeAtoms.Blueprint.Attr


public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.EquivariantPerfectObstructionTheory
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import TauCeti.Topology.Algebra.ProperAction.Basic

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


variable {m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY}
variable {hX : IsDeligneMumford X.X} {hY : IsAlgebraicStack Y.X}
variable {hGX : IsDeligneMumford (groupSchemeActionProduct G X).X}
variable {hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X} {hFlat : Flat G.hom}
variable (pot : EquivariantPerfectObstructionTheory m hX hY hGX hGY hFlat)

/-- The derived object of the underlying two-term bundle complex. -/
@[blueprint "equivariant_obstruction_underlying_object"]
noncomputable def EquivariantPerfectObstructionTheory.E : DerivedCategory (DifferentialStackModules X.X) :=
  DerivedCategory.Q.obj pot.underlying.resolution

/-- The specified full obstruction map followed by the canonical truncation. -/
@[blueprint "equivariant_obstruction_underlying_map"]
noncomputable def EquivariantPerfectObstructionTheory.phi :
    pot.E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj
      (pot.underlying.presentation.cotangentObject hX hY) :=
  pot.underlying.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _

end HodgeAtoms
