module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautological

variable {T : Scheme.{u}}

/-- The inverse, as a graded ring homomorphism, of the canonical affine graded symmetric-algebra
sections equivalence `gradedSymmetricAlgebraSectionsEquiv`. -/
def symmetricAlgebraSectionsGradedHomInv (D : QuasicoherentSheaf T) (U : T.Opens)
    (hU : IsAffineOpen U) :
    ((gradedSymmetricAlgebra T).obj D).obj.gradedSectionsGrading U →+*ᵍ
      SymmetricAlgebra.grading Γ(T, U) ((Scheme.Modules.sectionsFunctor U).obj D.obj) where
  toRingHom := (gradedSymmetricAlgebraSectionsEquiv D hU).symm.toRingHom
  map_mem {n x} hx :=
    (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff D hU n
      ((gradedSymmetricAlgebraSectionsEquiv D hU).symm x)).mp (by simpa using hx)

end SchemeTautological

end HodgeAtoms.Stack
