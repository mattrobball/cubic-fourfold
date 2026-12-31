module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_base_change_iso
public import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentPushforwardAdjoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

local notation "NodalComplex[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "OneTerm[" C "]" => CochainComplex.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" =>
  schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
local notation "Comparison[" f ", " f' ", " g ", " g' ", " sq "]" =>
  Scheme.Modules.derivedPushforwardBaseChange f f' g g'
    (CommSq.mk (CommSq.w (IsPullback.toCommSq sq)))

/-- The squarewise base-change equation for a scheme nodal trace family, rewritten
in the comparison form used by the nodal trace base-change uniqueness statement:
the derived pushforward base-change comparison and the shifted-line pullback map
built from `schemeNodalDualizingLineBaseChangeIso`. -/
@[blueprint "scheme_nodal_trace_square_comparison_eq"]
theorem schemeNodalTraceSquareComparisonEq (tr : SchemeNodalTraceFamily.{u})
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C} {f' : C' ⟶ S'}
    [PrestableFamily f] (sq : IsPullback g' f' f g) :
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    SchemeNodalTraceBaseChangeSquare tr sq ↔
      (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj DualizingLine[f]) ≫
        R[f'].map (α[g'].app (OneTerm[C].obj DualizingLine[f]) ≫
          DerivedCategory.Q.map
            (((HomologicalComplex.singleMapHomologicalComplex
              (Scheme.Modules.pullback g') (ComplexShape.up ℤ) (-1)).app
                DualizingLine[f]).hom ≫
              OneTerm[C'].map
                ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose inferInstance sq).hom)) ≫
        tr.trace f' =
      L[g].map (tr.trace f) ≫
        (Scheme.Modules.derivedPullbackStructureSheafIso g).hom := by
  rw [SchemeNodalTraceBaseChangeSquare_def, schemeShiftedLinePullback_def]
  exact Iff.rfl

end HodgeAtoms
