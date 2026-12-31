module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineImage
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineImage
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" =>
  HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage m
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

theorem NodalTraceChartComparison.normalizedImage_isIso_pushforwardComparison
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U : NodalSchemeChart f}
    {c : NodalTraceChartComparison (f := f) (hX := hX) (hS := hS) ω U}
    (h : c.normalizedImage) :
    letI : PrestableFamily U.family := U.prestable
    IsIso ((nativeEtaleDerivedPushforwardComparison U.family).app As[U.curve,U.family]) := by
  exact h.1

/-- Construct `normalizedImage` on a nodal trace chart comparison from invertibility of the
native-to-étale pushforward comparison, invertibility of the Cartesian derived comparison,
and compatibility of `c.image` with `c.shifted`. -/
theorem NodalTraceChartComparison.normalizedImage_of_parts
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U : NodalSchemeChart f}
    (c : NodalTraceChartComparison (f := f) (hX := hX) (hS := hS) ω U)
    (hpush : letI : PrestableFamily U.family := U.prestable
      IsIso ((nativeEtaleDerivedPushforwardComparison U.family).app As[U.curve, U.family]))
    (hmate : IsIso (nodalCartesianDerivedComparison U.cartesian hX hS DM[U.curve] DM[U.base]
      ((Shift[X]).obj ω)))
    (heq : letI : PrestableFamily U.family := U.prestable
      c.image.hom ≫ (nativeEtaleDerivedPushforwardComparison U.family).app As[U.curve, U.family] =
        nodalCartesianDerivedComparison U.cartesian hX hS DM[U.curve] DM[U.base]
          ((Shift[X]).obj ω) ≫
        (R(E[schemeStackMap U.family, DM[U.base], DM[U.curve]])).map c.shifted.hom) :
    c.normalizedImage :=
  ⟨hpush, hmate, heq⟩

end HodgeAtoms
