module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
import Mathlib.CategoryTheory.Bicategory.Grothendieck

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautological

variable {T : Scheme.{u}}

lemma projectiveBundleIsoRelativeProj_toBase (D : QuasicoherentSheaf T) :
    (projectiveBundleIsoRelativeProj D).hom ≫
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase =
      Scheme.Modules.projectiveBundleπ (D.obj : T.Modules) := by
  let F : T.Modules := D.obj
  apply colimit.hom_ext
  intro U
  refine (colimit.ι_desc_assoc _ U _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  have h1 :
      colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor ⟨U.1, U.2⟩ ≫
        ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase =
      Proj.toSpecCoeff (((gradedSymmetricAlgebra T).obj D).obj.gradedSectionsGrading U.1) ≫
        U.2.fromSpec :=
    ((gradedSymmetricAlgebra T).obj D).obj.relativeProjCover_f_relativeProjToBase ⟨U.1, U.2⟩
  refine (congrArg (projectiveBundleChartToRelProj D U ≫ ·) h1).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  have h2 :
      projectiveBundleChartToRelProj D U ≫
        Proj.toSpecCoeff (((gradedSymmetricAlgebra T).obj D).obj.gradedSectionsGrading U.1) =
      affineProjectiveBundle.π Γ(T, U.1) Γ(F, U.1) := by
    have hcoeff :
        Proj.map (symmetricAlgebraSectionsGradedHomInv D U.1 U.2)
          (symmetricAlgebraSectionsGradedHomInv_irrelevant D U.1 U.2) ≫
          Proj.toSpecCoeff (((gradedSymmetricAlgebra T).obj D).obj.gradedSectionsGrading U.1) =
        Proj.toSpecCoeff
          (SymmetricAlgebra.grading Γ(T, U.1) ((Scheme.Modules.sectionsFunctor U.1).obj D.obj)) :=
      Proj.map_toSpecCoeff _ (symmetricAlgebraSectionsGradedHomInv D U.1 U.2)
        (symmetricAlgebraSectionsGradedHomInv_irrelevant D U.1 U.2) (fun r => Subtype.ext <| by
          change (gradedSymmetricAlgebraSectionsEquiv D U.2).symm (algebraMap Γ(T, U.1) _ r) =
            algebraMap Γ(T, U.1) _ r
          exact AlgEquiv.commutes (gradedSymmetricAlgebraSectionsEquiv D U.2).symm r)
    refine hcoeff.trans ?_
    rw [Proj.toSpecCoeff_def]
    dsimp [affineProjectiveBundle.π]
    congr 2
  refine (congrArg (· ≫ U.2.fromSpec) h2).trans ?_
  have h3 :
      colimit.ι (projectiveBundleGluingData F).functor U ≫
          Scheme.Modules.projectiveBundleπ F =
        affineProjectiveBundle.π Γ(T, U.1) Γ(F, U.1) ≫
          U.2.fromSpec :=
    ((projectiveBundleGluingData F).ι_toBase U).trans (Category.assoc _ _ _)
  exact h3.symm

end SchemeTautological

end HodgeAtoms.Stack
