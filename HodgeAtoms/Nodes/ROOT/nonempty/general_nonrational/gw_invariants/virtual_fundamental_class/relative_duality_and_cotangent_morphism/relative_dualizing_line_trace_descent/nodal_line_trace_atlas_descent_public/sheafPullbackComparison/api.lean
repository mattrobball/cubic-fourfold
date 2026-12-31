module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.sheafPullbackComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.sheafPullbackComparison
public section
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
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0

/-- The sheaf pullback comparison is degree-zero cohomology of the pulled-back
normalized truncation projection followed by the single pullback comparison. -/
theorem NodalTraceData.sheafPullbackComparison_def
    {X S T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceData f hX hS tr)
    (a : StackInGroupoids.Hom T S) (hT : IsDeligneMumford T) :
    D.sheafPullbackComparison a hT =
      (H₀[T]).map ((L(E[a,hS,hT])).map
          (((DerivedCategory.TStructure.t (C := Mod[S])).truncGEπ 0).app
            (nodalLineImage f hX hS D.line) ≫ D.truncation.hom) ≫
        ringedToposSinglePullbackComparison E[a,hS,hT] 0
          ((H₀[S]).obj (nodalLineImage f hX hS D.line))) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[T]) 0).hom.app
        ((P(E[a,hS,hT])).obj ((H₀[S]).obj (nodalLineImage f hX hS D.line))) := by
  rfl

end HodgeAtoms
