module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The scheme degree-one quotient `π^* E^∨ ⟶ 𝒪(1)` on Hironaka's `P(E^∨)` is the transport
along `projectiveBundleIsoRelativeProj` of TauCeti's universal quotient on the relative
projective bundle of `E^∨`. -/
@[blueprint "schemeDegreeOneQuotient_universalQuotient"]
theorem schemeDegreeOneQuotient_universalQuotient {T : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf T) :
    let D := dualQuasicoherent E
    let e := projectiveBundleIsoRelativeProj D
    let he := projectiveBundleIsoRelativeProj_toBase D
    (Scheme.Modules.pullbackCongr he.symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp e.hom
          ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).inv.app D.obj ≫
        (Scheme.Modules.pullback e.hom).map
          (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient
            T D.obj) ≫
        eqToHom (by rfl) =
      schemeDegreeOneQuotient E := by
  rw [schemeDegreeOneQuotient_def, relProjDegreeOneQuotient_def]
  rfl

end HodgeAtoms.Stack
