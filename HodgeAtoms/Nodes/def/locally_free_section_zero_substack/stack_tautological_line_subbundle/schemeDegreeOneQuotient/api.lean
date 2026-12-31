module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.gradedSymmetricAlgebra_isGeneratedInDegreeOne
import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {T : Scheme.{u}}

/-- Unfolding equation for `schemeDegreeOneQuotient`: it is the pullback congruence along the
base identity, the inverse pullback-composition comparison, the pullback of the relative-Proj
degree-one quotient, and the canonical identification of the pulled-back twisting sheaf. -/
theorem schemeDegreeOneQuotient_def (E : FiniteLocallyFreeSheaf T) :
    schemeDegreeOneQuotient E =
      (Scheme.Modules.pullbackCongr
          (projectiveBundleIsoRelativeProj_toBase (dualQuasicoherent E)).symm).hom.app
            (dualQuasicoherent E).obj ≫
        (Scheme.Modules.pullbackComp (projectiveBundleIsoRelativeProj (dualQuasicoherent E)).hom
          ((gradedSymmetricAlgebra T).obj (dualQuasicoherent E)).obj.relativeProjToBase).inv.app
            (dualQuasicoherent E).obj ≫
        (Scheme.Modules.pullback (projectiveBundleIsoRelativeProj (dualQuasicoherent E)).hom).map
          (relProjDegreeOneQuotient (dualQuasicoherent E)) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj
          (projectiveBundleIsoRelativeProj (dualQuasicoherent E)).hom
          ⟨((gradedSymmetricAlgebra T).obj (dualQuasicoherent E)).obj.relativeProjTwistingSheaf 1,
            ((gradedSymmetricAlgebra T).obj (dualQuasicoherent E)).obj.isInvertible_relativeProjTwistingSheaf
              (gradedSymmetricAlgebra_isGeneratedInDegreeOne (dualQuasicoherent E)) 1⟩).symm := by
  refine eq_of_heq ((heq_of_eq (schemeDegreeOneQuotient.eq_def E)).trans ?_)
  dsimp (config := { proj := false, beta := false, iota := false }) only
  refine CategoryStruct.comp.hcongr_7 _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_
  case refine_1 => as_aux_lemma => rfl
  case refine_2 => as_aux_lemma => rfl
  case refine_3 => as_aux_lemma => rfl
  case refine_4 => as_aux_lemma => rfl
  case refine_5 => as_aux_lemma => rfl
  case refine_6 =>
    refine dcongr_heq ?_ ?_ ?_
    case refine_1 => as_aux_lemma => rfl
    case refine_2 =>
      intro t₁ t₂ h
      cases h
      as_aux_lemma => rfl
    case refine_3 =>
      intro h₁ h₂
      as_aux_lemma => rfl
  case refine_7 =>
    refine CategoryStruct.comp.hcongr_7 _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_
    case refine_1 => as_aux_lemma => rfl
    case refine_2 => as_aux_lemma => rfl
    case refine_3 => as_aux_lemma => rfl
    case refine_4 => as_aux_lemma => rfl
    case refine_5 => as_aux_lemma => rfl
    case refine_6 => as_aux_lemma => rfl
    case refine_7 =>
      refine CategoryStruct.comp.hcongr_7 _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_
      all_goals as_aux_lemma => rfl

end HodgeAtoms.Stack
