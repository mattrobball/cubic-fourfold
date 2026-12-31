module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.relative_segre

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Opposite SymmetricAlgebra
open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- The natural relative Segre closed immersion over the base scheme. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding"]
noncomputable def relativeSegreEmbedding (S : Scheme.{u}) (F G : S.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent]
    [SheafOfModules.IsFiniteType.{u} F] [SheafOfModules.IsFiniteType.{u} G] :
    { i : pullback F.projectiveBundleπ G.projectiveBundleπ ⟶ (F ⊗ G).projectiveBundle //
      IsClosedImmersion i ∧
        i ≫ (F ⊗ G).projectiveBundleπ =
          pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ } :=
  by
    refine ⟨RelativeSegre.relativeSegreMorphism S F G, ?_,
      RelativeSegre.relative_segre_over S F G⟩
    let Y := (F ⊗ G).projectiveBundle
    apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
      (fun U : Y.affineOpens => (U : Y.Opens)) (iSup_affineOpens_eq_top Y)
    intro U
    have h := RelativeSegre.relative_segre_affine_sections S F G U
    exact @IsClosedImmersion.of_surjective_of_isAffine _ _ h.1 U.property
      ((RelativeSegre.relativeSegreMorphism S F G) ∣_ (U : Y.Opens)) h.2

end HodgeAtoms
