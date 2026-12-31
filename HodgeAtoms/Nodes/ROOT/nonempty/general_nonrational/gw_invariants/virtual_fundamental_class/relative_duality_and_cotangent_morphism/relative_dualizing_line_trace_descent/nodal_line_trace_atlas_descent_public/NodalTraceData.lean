module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.isNormalized
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

@[expose] public noncomputable section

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
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0








-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.



open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)













/-- The descended invertible module and the degree-zero trace of its shifted direct image,
with the normalized scheme comparisons on a covering system of charts. -/
structure NodalTraceData
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (tr : SchemeNodalTraceFamily.{u}) where
  hasCharts : hasAffineNodalSchemeCharts f
  line : Mod[X]
  invertible : TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf (Oet[X])) line
  qc : SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[X])) line
  normalizedSchemeTrace : IsNormalizedSchemeTraceFamily tr
  imageQc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[S]))
    ((DerivedCategory.homologyFunctor (Mod[S]) i).obj (nodalLineImage f hX hS line))
  imageGE : (nodalLineImage f hX hS line).IsGE (-1)
  imageLE : (nodalLineImage f hX hS line).IsLE 0
  truncation : ((DerivedCategory.TStructure.t (C := Mod[S])).truncGE 0).obj
      (nodalLineImage f hX hS line) ≅ (Single[S]).obj ((H₀[S]).obj (nodalLineImage f hX hS line))
  normalized : (H₀[S]).map
      (((DerivedCategory.TStructure.t (C := Mod[S])).truncGEπ 0).app
        (nodalLineImage f hX hS line) ≫ truncation.hom) ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[S]) 0).hom.app
      ((H₀[S]).obj (nodalLineImage f hX hS line)) =
    𝟙 ((H₀[S]).obj (nodalLineImage f hX hS line))
  sheafTrace : (H₀[S]).obj (nodalLineImage f hX hS line) ⟶
    SheafOfModules.unit (ringCatSheaf (Oet[S]))
  chart : ∀ U : NodalSchemeChart f, NodalTraceChartComparison (hX := hX) (hS := hS) line U
  normalizedChart : ∀ U,
    let K := nodalLineImage f hX hS line
    let τ := ((DerivedCategory.TStructure.t (C := Mod[S])).truncGEπ 0).app K ≫
      truncation.hom ≫ (Single[S]).map sheafTrace
    (chart U).isNormalized tr τ





















end HodgeAtoms
