module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility

/-!
# The line compatibility of a chart refinement, unfolded
-/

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
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

/-- Unfolding of the compatibility of the two shifted-line identifications under a scheme
refinement. -/
theorem NodalChartRefinement.lineCompatibility_def
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S} {ω : Mod[X]}
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V)
    (b : NodalTraceChartComparison (hX := hX) (hS := hS) ω U) (c : NodalTraceChartComparison (hX := hX) (hS := hS) ω V) :
    r.lineCompatibility b c ↔
    letI : PrestableFamily U.family := U.prestable
    letI : PrestableFamily V.family := V.prestable
    let k := r.curveMap
    let kE := E[schemeStackMap k,DM[U.curve],DM[V.curve]]
    let A := As[U.curve,U.family]
    let χ := dmEtaleDerivedTriangleComparison U.toCurve (schemeStackMap k) V.toCurve
      r.curveCell (DM[U.curve]) hX (DM[V.curve])
    let d := (nativeEtaleDerivedPullbackComparison k).app A
    let d' := schemeShiftedLinePullback U.family V.family r.baseMap k r.cartesian U.prestable
    χ.inv.app ((Shift[X]).obj ω) ≫
        (L(kE)).map b.shifted.hom ≫ d ≫ (J[V.curve]).map d' = c.shifted.hom := by
  rfl

end HodgeAtoms
