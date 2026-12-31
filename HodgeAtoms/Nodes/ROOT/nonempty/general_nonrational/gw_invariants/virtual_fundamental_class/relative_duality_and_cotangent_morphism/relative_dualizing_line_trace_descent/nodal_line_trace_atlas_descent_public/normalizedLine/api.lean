module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.normalizedLine
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.normalizedLine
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
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)

/-- The normalized line predicate unfolds to the single comparison being an
isomorphism and the shifted comparison agreeing with the shifted line
pullback of the line comparison. -/
theorem NodalTraceChartComparison.normalizedLine_iff
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U : NodalSchemeChart f}
    (c : NodalTraceChartComparison (f := f) (hX := hX) (hS := hS) ω U) :
    c.normalizedLine ↔
      letI := U.prestable
      IsIso (nativeEtaleSingleComparison U.curve (-1) ωs[U.family]) ∧
        c.shifted.hom ≫ nativeEtaleSingleComparison U.curve (-1) ωs[U.family] =
          shiftedLinePullback E[U.toCurve, hX, DM[U.curve]] ω U.etaleLine
            c.line.hom :=
  Iff.rfl

end HodgeAtoms
