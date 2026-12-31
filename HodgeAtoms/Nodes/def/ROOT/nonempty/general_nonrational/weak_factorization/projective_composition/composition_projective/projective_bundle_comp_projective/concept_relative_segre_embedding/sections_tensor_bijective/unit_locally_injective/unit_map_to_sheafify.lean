module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

@[expose] public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Opposite
open scoped TensorProduct

namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules)

/-- For a scheme S and O_S-modules F and G, the underlying presheaf map of the sheafification unit at the presheaf tensor product F.val tensor G.val is the Grothendieck sheafification map. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_bijective.unit_locally_injective.unit_map_to_sheafify"]
lemma unitMapToSheafify :
    ((PresheafOfModules.toPresheaf (S.presheaf ⋙ forget₂ CommRingCat RingCat)).map
      ((TauCeti.SheafOfModules.sheafificationForgetAdjunction S.sheaf).unit.app
        (F.val ⊗ G.val))) =
    CategoryTheory.toSheafify (Opens.grothendieckTopology S) (F.val ⊗ G.val).presheaf := by
  have hAdj :
      TauCeti.SheafOfModules.sheafificationForgetAdjunction S.sheaf =
        PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf S.sheaf).obj) := by
    apply CategoryTheory.Adjunction.ext_counit
    ext M
    simp [TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app,
      TauCeti.SheafOfModules.sheafificationIso_hom]
  rw [hAdj]
  exact PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
    (α := 𝟙 (TauCeti.SheafOfModules.ringCatSheaf S.sheaf).obj) (F.val ⊗ G.val)

end HodgeAtoms.RelativeSegre
