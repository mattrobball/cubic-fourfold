module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
import Mathlib.CategoryTheory.Bicategory.Grothendieck

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautological

variable {T : Scheme.{u}}

/-- The canonical degree-one quotient `π^* E^∨ ⟶ 𝒪(1)` on `P(E) = Proj_T(Sym E^∨)`. -/
def schemeDegreeOneQuotient (E : FiniteLocallyFreeSheaf T) :
    (Scheme.Modules.pullback
        (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules))).obj E.dual.obj ⟶
      (schemeTautologicalO1 (dualQuasicoherent E)).obj :=
  let D := dualQuasicoherent E
  let A := (gradedSymmetricAlgebra T).obj D
  let e := projectiveBundleIsoRelativeProj D
  let he := projectiveBundleIsoRelativeProj_toBase D
  let O1rel : InvertibleSheaf A.obj.relativeProj :=
    ⟨A.obj.relativeProjTwistingSheaf 1,
      A.obj.isInvertible_relativeProjTwistingSheaf
        (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩
  (Scheme.Modules.pullbackCongr he.symm).hom.app D.obj ≫
    (Scheme.Modules.pullbackComp e.hom A.obj.relativeProjToBase).inv.app D.obj ≫
    (Scheme.Modules.pullback e.hom).map (relProjDegreeOneQuotient D) ≫
    eqToHom (InvertibleSheaf.pullback_obj_obj e.hom O1rel).symm

end SchemeTautological

end HodgeAtoms.Stack
