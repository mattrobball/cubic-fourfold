module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.sheafPullbackComparison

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
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)








-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.



open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

























/-- The local equation on the actual sheaf map in degree zero, using the
normalized scheme trace and the comparison given by flat pullback. -/
def NodalTraceChartComparison.transportsSheafTrace
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {tr : SchemeNodalTraceFamily.{u}}
    {D : NodalTraceData f hX hS tr} {U : NodalSchemeChart f}
    (c : NodalTraceChartComparison (hX := hX) (hS := hS) D.line U) : Prop := by
  letI : PrestableFamily U.family := U.prestable
  let aE := E[U.toBase,hS,DM[U.base]]
  let F := modulePullback (Oet[S]) (Oet[schemeStack U.base]) aE
  letI := modulePullbackMonoidal (Oet[S]) (Oet[schemeStack U.base]) aE
  let v := D.sheafPullbackComparison U.toBase (DM[U.base])
  let H := H₀[schemeStack U.base]
  let η := Functor.OplaxMonoidal.η F
  exact IsIso v ∧ v ≫ F.map D.sheafTrace ≫ η =
    H.map (c.image.hom ≫ U.etaleTrace tr) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[schemeStack U.base]) 0).hom.app
        (SheafOfModules.unit (ringCatSheaf (Oet[schemeStack U.base])))









end HodgeAtoms
