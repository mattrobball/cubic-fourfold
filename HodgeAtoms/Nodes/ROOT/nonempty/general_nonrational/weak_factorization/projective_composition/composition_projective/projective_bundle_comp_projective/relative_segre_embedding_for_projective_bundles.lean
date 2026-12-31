module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding

/-!
# The relative Segre morphism is a closed immersion

The existing `relativeSegreEmbedding` supplies the natural map
`P_S(F) ×_S P_S(G) ⟶ P_S(F ⊗ G)` together with its compatibility with the
structure morphisms to `S`.
-/

public section

universe u

open AlgebraicGeometry

namespace HodgeAtoms

/-- For finite-type quasi-coherent modules, the natural relative Segre morphism
is a closed immersion over the base scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_segre_embedding_for_projective_bundles"]
theorem relativeSegreEmbedding_isClosedImmersion
    (S : Scheme.{u}) (F G : S.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent]
    [SheafOfModules.IsFiniteType.{u} F] [SheafOfModules.IsFiniteType.{u} G] :
    IsClosedImmersion (relativeSegreEmbedding S F G).val :=
  (relativeSegreEmbedding S F G).property.1

end HodgeAtoms
