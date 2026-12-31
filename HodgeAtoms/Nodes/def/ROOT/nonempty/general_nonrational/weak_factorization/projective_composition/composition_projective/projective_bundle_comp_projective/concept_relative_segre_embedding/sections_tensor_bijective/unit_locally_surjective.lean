module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_bijective.unit_locally_injective.unit_map_to_sheafify

@[expose] public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Opposite
open scoped TensorProduct

namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules)

/-- Let S be a scheme and F and G be O_S-modules. The sheafification unit at the presheaf tensor product F.val tensor G.val is locally surjective for the open-cover topology on S. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_bijective.unit_locally_surjective"]
lemma unitLocallySurjective :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology S)
      ((PresheafOfModules.toPresheaf (S.presheaf ⋙ forget₂ CommRingCat RingCat)).map
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction S.sheaf).unit.app
          (F.val ⊗ G.val))) := by
  rw [unitMapToSheafify S F G]
  exact Presheaf.isLocallySurjective_toSheafify' (J := Opens.grothendieckTopology S) (F.val ⊗ G.val).presheaf

end HodgeAtoms.RelativeSegre
