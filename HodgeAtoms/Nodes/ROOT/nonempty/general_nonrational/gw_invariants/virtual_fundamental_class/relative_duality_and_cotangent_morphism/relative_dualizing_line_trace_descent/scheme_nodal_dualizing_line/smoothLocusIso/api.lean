module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_locus_identity_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Unfolding formula for `schemeNodalDualizingLine_smoothLocusIso` on the identity chart of the
relative smooth locus. -/
theorem schemeNodalDualizingLine_smoothLocusIso_eq
    {B S C : Scheme.{u}} (sS : S ⟶ B) (sC : C ⟶ B)
    (f : C ⟶ S) (hf_comm : f ≫ sS = sC) [TauCeti.AlgebraicGeometry.PrestableFamily f] :
    let V := f.smoothLocus
    let g := V.ι ≫ f
    let Ω : V.toScheme.Modules := (schemeDifferentialPair g).1
    let h := smoothLocus_identityChartData f
    let hi := h.2.choose
    let A : LCICurveChart f :=
      { W := V.toScheme
        e := V.ι
        etale := inferInstance
        P := V.toScheme
        p := g
        d := 1
        positive := le_rfl
        smooth := h.1
        i := 𝟙 V.toScheme
        regular := hi
        comm := Category.id_comp g
        conormalRank := h.2.choose_spec }
    letI : IsClosedImmersion (𝟙 V.toScheme) := hi.1
    let F := Scheme.Modules.pullback (𝟙 V.toScheme)
    let e₀ := (SheafOfModules.exteriorPowerZeroIso V.toScheme.sheaf).app
      (Scheme.Hom.conormal (𝟙 V.toScheme)).obj
    let e₁ := (SheafOfModules.exteriorPowerOneIso V.toScheme.sheaf).app (F.obj Ω) ≪≫
      (Scheme.Modules.pullbackId V.toScheme).app Ω
    let eDual := (MonoidalClosed.internalHom.mapIso e₀.symm.op).app (𝟙_ V.toScheme.Modules) ≪≫
      (MonoidalClosed.unitNatIso.app (𝟙_ V.toScheme.Modules)).symm
    schemeNodalDualizingLine_smoothLocusIso sS sC f hf_comm =
      schemeNodalDualizingLine_chartIso sS sC f hf_comm A ≪≫
        eqToIso (HodgeAtoms.localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
          A.conormalRank) ≪≫
        MonoidalCategory.tensorIso e₁ eDual ≪≫ (MonoidalCategory.rightUnitor Ω) := by
  rfl

end HodgeAtoms
