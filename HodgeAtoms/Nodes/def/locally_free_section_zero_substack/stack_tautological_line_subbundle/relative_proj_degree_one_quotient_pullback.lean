module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relative_quotient_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1_pullbackHom_UQ

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

universe u

/-- Pulling back the relative degree-one quotient along the base change projection
and the map of an epimorphism gives a factorization of the new quotient. -/
@[blueprint "relative_proj_degree_one_quotient_pullback"]
theorem relativeProj_degreeOneQuotient_pullback {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (φ : ((QuasicoherentSheaf.pullback g).obj D).obj ⟶ D'.obj) [Epi φ]
    (m : (pullback g).obj D.obj ⟶ D'.obj)
    (hm : eqToHom (QuasicoherentSheaf.pullback_obj_obj g D).symm ≫ φ = m)
    (k : ((gradedSymmetricAlgebra T').obj D').obj.relativeProj ⟶
      ((gradedSymmetricAlgebra T).obj D).obj.relativeProj)
    (hk : k = projectiveBundle.mapOfEpi φ ≫ projectiveBundle.pullbackHom g D) :
    let r := ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase
    let r' := ((gradedSymmetricAlgebra T').obj D').obj.relativeProjToBase
    ∃ w : k ≫ r = r' ≫ g,
    ∃ ψ : (pullback k).obj (((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1) ⟶
        ((gradedSymmetricAlgebra T').obj D').obj.relativeProjTwistingSheaf 1,
      (pullbackComp r' g).hom.app D.obj ≫ (pullbackCongr w.symm).hom.app D.obj ≫
        (pullbackComp k r).inv.app D.obj ≫ (pullback k).map (relProjDegreeOneQuotient D) ≫ ψ =
      (pullback r').map m ≫
        relProjDegreeOneQuotient D' := by
  subst hk
  obtain ⟨w, ψ, hψ⟩ := relative_quotient_comp g D ((QuasicoherentSheaf.pullback g).obj D) D'
    (projectiveBundle.pullbackHom g D) (projectiveBundle.pullbackHom_projection g D)
    (eqToHom (QuasicoherentSheaf.pullback_obj_obj g D).symm) φ m hm
    (HodgeAtoms.sectionsMapPullsO1_twistPullbackIso g D).hom
    (HodgeAtoms.sectionsMapPullsO1_pullbackHom_UQ g D)
  refine ⟨w, ψ, ?_⟩
  convert hψ using 1
  apply eq_of_heq
  apply CategoryStruct.comp.hcongr_7
  case e_1 => as_aux_lemma => exact Eq.refl _
  case e_2 => as_aux_lemma => exact HEq.rfl
  case e_3 => as_aux_lemma => exact HEq.rfl
  case e_4 => as_aux_lemma => exact HEq.rfl
  case e_5 => as_aux_lemma => exact HEq.rfl
  case e_6 => as_aux_lemma => exact HEq.rfl
  case e_7 =>
    apply CategoryStruct.comp.hcongr_7
    case e_1 => as_aux_lemma => exact Eq.refl _
    case e_2 => as_aux_lemma => exact HEq.rfl
    case e_3 => as_aux_lemma => exact HEq.rfl
    case e_4 => as_aux_lemma => exact HEq.rfl
    case e_5 => as_aux_lemma => exact HEq.rfl
    case e_6 =>
      apply dcongr_heq
      case hargs => as_aux_lemma => exact HEq.rfl
      case ht =>
        intro t₁ t₂ ht
        cases ht
        as_aux_lemma => exact Eq.refl _
      case hf =>
        intro hdom hcod
        apply dcongr_heq
        case hargs =>
          apply dcongr_heq
          case hargs => as_aux_lemma => exact HEq.rfl
          case ht =>
            intro t₁ t₂ ht
            as_aux_lemma => exact Eq.refl _
          case hf =>
            intro h₁ h₂
            as_aux_lemma => exact HEq.rfl
        case ht =>
          intro t₁ t₂ ht
          as_aux_lemma => exact Eq.refl _
        case hf =>
          intro h₁ h₂
          as_aux_lemma => exact HEq.rfl
    case e_7 =>
      apply CategoryStruct.comp.hcongr_7
      case e_1 => as_aux_lemma => exact Eq.refl _
      case e_2 => as_aux_lemma => exact HEq.rfl
      case e_3 => as_aux_lemma => exact HEq.rfl
      case e_4 => as_aux_lemma => exact HEq.rfl
      case e_5 => as_aux_lemma => exact HEq.rfl
      case e_6 =>
        apply dcongr_heq
        case hargs => as_aux_lemma => exact HEq.rfl
        case ht =>
          intro t₁ t₂ ht
          cases ht
          as_aux_lemma => exact Eq.refl _
        case hf =>
          intro h₁ h₂
          apply dcongr_heq
          case hargs =>
            apply dcongr_heq
            case hargs => as_aux_lemma => exact HEq.rfl
            case ht =>
              intro t₁ t₂ ht
              as_aux_lemma => exact Eq.refl _
            case hf =>
              intro h₁ h₂
              as_aux_lemma => exact HEq.rfl
          case ht =>
            intro t₁ t₂ ht
            as_aux_lemma => exact Eq.refl _
          case hf =>
            intro h₁ h₂
            as_aux_lemma => exact HEq.rfl
      case e_7 =>
        apply CategoryStruct.comp.hcongr_7
        case e_1 => as_aux_lemma => exact Eq.refl _
        case e_2 => as_aux_lemma => exact HEq.rfl
        case e_3 => as_aux_lemma => exact HEq.rfl
        case e_4 => as_aux_lemma => exact HEq.rfl
        case e_5 => as_aux_lemma => exact HEq.rfl
        case e_6 =>
          apply dcongr_heq
          case hargs => as_aux_lemma => exact HEq.rfl
          case ht =>
            intro t₁ t₂ ht
            as_aux_lemma => exact Eq.refl _
          case hf =>
            intro h₁ h₂
            as_aux_lemma => exact HEq.rfl
        case e_7 => as_aux_lemma => exact HEq.rfl

end HodgeAtoms.Stack
