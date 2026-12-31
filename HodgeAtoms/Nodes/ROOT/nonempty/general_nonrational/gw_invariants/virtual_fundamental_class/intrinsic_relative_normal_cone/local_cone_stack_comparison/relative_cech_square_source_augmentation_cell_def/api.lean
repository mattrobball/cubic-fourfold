module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Defining unfolding lemma for `relativeCechSquareSourceAugmentationCell` in terms of
`relativeCechSquareAugmentationIso`. -/
@[blueprint "relative_cech_square_source_augmentation_cell_def"]
theorem relativeCechSquareSourceAugmentationCell_def
    {X S X' S' : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor)
    (b : a'.U ⟶ a.U)
    (e : HodgeAtoms.Stack.ofPresheafHom (yoneda.map b) ≫ a.map ≅ a'.map ≫ h)
    (n : SemiSimplexCategoryᵒᵖ) :
    relativeCechSquareSourceAugmentationCell hS hS' f f' hf hf' h h' comm a a' b e n =
      relativeCechSquareAugmentationIso hS hS' f f' hf hf' h h' comm a a' b e
        (fun j W => (relativeCechSquareHasPoints_iff.mp
          (relativeCechSquareMaps_hasPoints hS hS' f f' hf hf' h h' comm a a' b e) j W).1) n := by
  rfl

end HodgeAtoms.Stack
