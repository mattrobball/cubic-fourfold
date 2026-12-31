module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
public import TauCeti.AlgebraicGeometry.Modules.Localization

@[expose] public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Opposite
open scoped TensorProduct

namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- Let S be a scheme and F and G be quasi-coherent O_S-modules. For every affine open U of S and every section f of O_S over U, the restriction map of the presheaf tensor product F.val tensor G.val from U to the basic open D(f) is localization at the powers of f. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_bijective.tensor_localization"]
lemma tensorLocalization (U : S.Opens) (hU : IsAffineOpen U) (f : Γ(S, U)) :
    IsLocalizedModule (.powers f)
      (((F.val ⊗ G.val : PresheafOfModulesOfCommRing S.presheaf)).map
        (homOfLE (S.basicOpen_le f)).op).hom := by
  exact AlgebraicGeometry.Scheme.Modules.isLocalizedModule_tensorObj_map_basicOpen
    (M := F) (N := G) hU f

end HodgeAtoms.RelativeSegre
