module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleTrace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineImage

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (ringCatSheaf (Oet[X])))
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)


/-- The canonical pullback map on the structure sheaf in degree zero. -/
def etaleStructureSheafPullback
    {S T : StackInGroupoids.{u}} (a : StackInGroupoids.Hom T S)
    (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) :
    (L(E[a,hS,hT])).obj Unit[S] ⟶ Unit[T] := by
  let aE := E[a,hS,hT]
  letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) aE
  exact ringedToposSinglePullbackComparison aE 0 (SheafOfModules.unit (ringCatSheaf (Oet[S]))) ≫
    (Single[T]).map (Functor.OplaxMonoidal.η (modulePullback (Oet[S]) (Oet[T]) aE))






-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.



open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)










def NodalTraceChartComparison.transportsTrace
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U : NodalSchemeChart f}
    (c : NodalTraceChartComparison (f := f) (hX := hX) (hS := hS) ω U)
    (tr : SchemeNodalTraceFamily.{u}) (τ : nodalLineImage f hX hS ω ⟶ Unit[S]) : Prop := by
  letI : PrestableFamily U.family := U.prestable
  let a := U.toBase
  let aE := E[a,hS,DM[U.base]]
  let j := nativeEtaleStructureSheaf U.base
  exact IsIso j ∧
    (L(aE)).map τ ≫ etaleStructureSheafPullback a hS (DM[U.base]) =
      c.image.hom ≫ U.etaleTrace tr
























end HodgeAtoms
