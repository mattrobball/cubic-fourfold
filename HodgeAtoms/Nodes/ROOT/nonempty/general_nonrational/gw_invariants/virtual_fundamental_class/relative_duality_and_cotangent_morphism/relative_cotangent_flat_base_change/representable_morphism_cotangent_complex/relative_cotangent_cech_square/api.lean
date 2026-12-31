module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
local notation "ObjectAug'" => relativeCechEtaleObjectAugmentation

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `relativeCechSquareComposeLift`. -/
theorem relativeCechSquareComposeLift_def
    {X X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS' : IsAlgebraicStack S')
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (a' : SmoothAtlas S'.toSchPseudofunctor)
    (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f' a'.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (k : relativeCechEtaleLift hS' f' hf' a' U V')
    (l : ((sectionPairFunctor h' hX hX').obj V).obj.obj (op V')) :
    relativeCechSquareComposeLift hX hX' hS' f' hf' h' a' U V V' k l =
      ⟨k.liftedMap ≫ l.1,
        whiskerRightIso k.comparison h' ≪≫ associator (SpaceMap k.liftedMap.hom) V'.v h' ≪≫
          whiskerLeftIso (SpaceMap k.liftedMap.hom) l.2.symm ≪≫
          (associator (SpaceMap k.liftedMap.hom) (SpaceMap l.1.hom) V.v).symm ≪≫
          whiskerRightIso (show SpaceMap (k.liftedMap.hom ≫ l.1.hom) ≅
            SpaceMap k.liftedMap.hom ≫ SpaceMap l.1.hom from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} k.liftedMap.hom l.1.hom).symm V.v⟩ := by
  rfl

end HodgeAtoms.Stack
