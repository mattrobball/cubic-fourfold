module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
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

/-- The canonical degree-one quotient `π^* D ⟶ 𝒪(1)` on Hironaka's projective bundle
`P(D) = Proj_T(Sym D)` for an arbitrary quasi-coherent sheaf `D` on `T`. -/
@[blueprint "HodgeAtoms.Stack.schemeQuasicoherentDegreeOneQuotient"]
def schemeQuasicoherentDegreeOneQuotient (D : QuasicoherentSheaf T) :
    (Scheme.Modules.pullback
        (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules))).obj D.obj ⟶
      (schemeTautologicalO1 D).obj :=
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

/-- The canonical degree-one quotient is the relative Proj quotient, transported along the
projective-bundle isomorphism: reindex the pullback along the identification of the two
structure morphisms, pass to the iterated pullback along the isomorphism and the structure
morphism, apply the pullback of the relative degree-one quotient, and identify the pulled-back
relative twisting sheaf with `𝒪(1)` on `P(D)`. -/
theorem schemeQuasicoherentDegreeOneQuotient_eq (D : QuasicoherentSheaf T) :
    schemeQuasicoherentDegreeOneQuotient D =
      (Scheme.Modules.pullbackCongr
          (projectiveBundleIsoRelativeProj_toBase D).symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp (projectiveBundleIsoRelativeProj D).hom
          ((gradedSymmetricAlgebra T).obj D).obj.relativeProjToBase).inv.app D.obj ≫
        (Scheme.Modules.pullback (projectiveBundleIsoRelativeProj D).hom).map
          (relProjDegreeOneQuotient D) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj (projectiveBundleIsoRelativeProj D).hom
          ⟨((gradedSymmetricAlgebra T).obj D).obj.relativeProjTwistingSheaf 1,
            ((gradedSymmetricAlgebra T).obj D).obj.isInvertible_relativeProjTwistingSheaf
              (gradedSymmetricAlgebra_isGeneratedInDegreeOne D) 1⟩).symm := by
  refine eq_of_heq ((heq_of_eq (schemeQuasicoherentDegreeOneQuotient.eq_def D)).trans ?_)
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

end SchemeTautological

end HodgeAtoms.Stack
