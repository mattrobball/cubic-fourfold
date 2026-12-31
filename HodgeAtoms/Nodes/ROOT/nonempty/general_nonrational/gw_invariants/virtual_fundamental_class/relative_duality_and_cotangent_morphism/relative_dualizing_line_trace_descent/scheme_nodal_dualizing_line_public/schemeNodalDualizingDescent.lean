module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_chart_overlap_morphisms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line_invertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_chart_refinement_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescentOfCover

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open Pseudofunctor.LocallyDiscreteOpToCat
open scoped MonoidalCategory

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line

open etale_invertible_sheaf_effective_descent (invertibleSheafPseudofunctor effectiveDescent)

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

local notation "Comparison[" f ", " A ", " B ", " r ", " h "]" =>
  Exists.choose (ExistsUnique.exists (local_orientation_comparison_exists f A B r h))

variable {B S C : Scheme.{u}}
  (sS : S ⟶ B) (sC : C ⟶ B)
  (f : C ⟶ S) (hf_comm : f ≫ sS = sC) [TauCeti.AlgebraicGeometry.PrestableFamily f]

/-- Effective descent applied to the local determinant lines and their normalized transitions,
with its comparison isomorphisms on every étale lci chart. -/
noncomputable def schemeNodalDualizingDescent :
    Σ L : TauCeti.AlgebraicGeometry.InvertibleSheaf C,
      { φ : ∀ A : LCICurveChart f, (Scheme.Modules.pullback A.e).obj L.obj ≅ Line[A] //
        ∀ (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e),
          (Scheme.Modules.pullback r).mapIso (φ A) ≪≫ Comparison[f, A, B, r, hr] =
            (Scheme.Modules.pullbackComp r A.e).app L.obj ≪≫
              (Scheme.Modules.pullbackCongr hr).app L.obj ≪≫ φ B } := by
  let _ := hf_comm
  exact schemeNodalDualizingDescentOfCover f (nodalChart_refinement_cover f)

/-- The relative nodal dualizing line, obtained by effective étale descent of the
local conormal determinant lines with their normalized transitions. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line"]
noncomputable def schemeNodalDualizingLine : C.Modules :=
  (schemeNodalDualizingDescent sS sC f hf_comm).1.obj



/-- The isomorphism for `A` supplied by the chart component of the effective descent data. -/
@[blueprint "HodgeAtoms.schemeNodalDualizingLine_chartIso"]
noncomputable def schemeNodalDualizingLine_chartIso (A : LCICurveChart f) :
    (Scheme.Modules.pullback A.e).obj (schemeNodalDualizingLine sS sC f hf_comm) ≅ Line[A] :=
  (schemeNodalDualizingDescent sS sC f hf_comm).2.1 A



end HodgeAtoms
