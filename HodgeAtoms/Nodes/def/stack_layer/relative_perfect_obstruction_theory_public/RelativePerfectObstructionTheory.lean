module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.Algebra.Category.Grp.Zero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack


attribute [local instance] smallEtaleHasDerivedCategory

local notation "Ring" X => TauCeti.SheafOfModules.ringCatSheaf
  (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- A globally presented relative perfect obstruction theory on a Deligne–Mumford stack
over an algebraic stack. The target is the full relative cotangent complex. -/
@[blueprint "relative_perfect_obstruction_theory"]
structure RelativePerfectObstructionTheory
    {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (hX : IsDeligneMumford X) (hY : IsAlgebraicStack Y) where
  presentation : RelativeDmCotangentPresentation f
  resolution : CochainComplex (SheafOfModules.{u + 1} (Ring X)) ℤ
  boundedBelow : resolution.IsStrictlyGE (-1)
  boundedAbove : resolution.IsStrictlyLE 0
  finiteLocallyFreeMinusOne :
    SheafOfModules.isFiniteLocallyFree (Ring X) (resolution.X (-1))
  finiteLocallyFreeZero :
    SheafOfModules.isFiniteLocallyFree (Ring X) (resolution.X 0)
  morphism : DerivedCategory.Q.obj resolution ⟶ presentation.cotangentObject hX hY
  isoH0 : IsIso ((DerivedCategory.homologyFunctor _ 0).map morphism)
  epiHMinus1 : Epi ((DerivedCategory.homologyFunctor _ (-1)).map morphism)




end HodgeAtoms.Stack
