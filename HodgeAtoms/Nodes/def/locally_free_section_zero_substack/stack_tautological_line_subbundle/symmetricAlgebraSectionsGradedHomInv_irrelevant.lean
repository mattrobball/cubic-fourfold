module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.symmetricAlgebraSectionsGradedHomInv
import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautological

variable {T : Scheme.{u}}

lemma symmetricAlgebraSectionsGradedHomInv_irrelevant (D : QuasicoherentSheaf T) (U : T.Opens)
    (hU : IsAffineOpen U) :
    HomogeneousIdeal.irrelevant
        (SymmetricAlgebra.grading Γ(T, U) ((Scheme.Modules.sectionsFunctor U).obj D.obj)) ≤
      (HomogeneousIdeal.irrelevant
        (((gradedSymmetricAlgebra T).obj D).obj.gradedSectionsGrading U)).map
        (symmetricAlgebraSectionsGradedHomInv D U hU) := by
  exact HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (gradedSymmetricAlgebraSectionsEquiv D hU).symm.surjective

end SchemeTautological

end HodgeAtoms.Stack
