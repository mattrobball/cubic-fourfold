module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- Restriction of an augmentation lift precomposes its underlying space map. -/
theorem relativeCechEtalePullbackRepresentable_map_liftedMap
    {U E : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (p : relativeCechEtaleLift hS f hf a U W) (d : E ⟶ U) :
    d.hom.left ≫ p.liftedMap = ((relativeCechEtalePullbackRepresentable hS f hf a W).map d.op p).liftedMap := by
  rfl

/-- The comparison 2-cell of a restricted augmentation lift is the augmentation
naturality 2-cell followed by the whiskered comparison of the original lift. -/
theorem relativeCechEtalePullbackRepresentable_map_comparison
    {U E : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (p : relativeCechEtaleLift hS f hf a U W) (d : E ⟶ U) :
    ((relativeCechEtalePullbackRepresentable hS f hf a W).map d.op p).comparison =
      relativeCechEtaleAugmentationNaturality hS f hf a d ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom d.hom.left.hom) p.comparison ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (show (ofPresheafHom d.hom.left.hom ≫ ofPresheafHom p.liftedMap.hom) ≅
              ofPresheafHom (d.hom.left ≫ p.liftedMap).hom from
            (CategoryTheory.Pseudofunctor.ofPresheafMapComp d.hom.left.hom
              p.liftedMap.hom).symm) W.v := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Equal augmentation lifts have comparisons differing by the `eqToIso` of the
equality of their underlying space maps. -/
theorem relativeCechEtaleLift_comparison_congr
    {U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {l l' : relativeCechEtaleLift hS f hf a U W} (h : l = l')
    (hk : l.liftedMap = l'.liftedMap) :
    l.comparison ≪≫
        eqToIso (congrArg (fun k : U.obj.left ⟶ W.V => ofPresheafHom k.hom ≫ W.v) hk) =
      l'.comparison := by
  cases h
  cases hk
  rw [show congrArg (fun k : U.obj.left ⟶ W.V => ofPresheafHom k.hom ≫ W.v) rfl = rfl from rfl]
  exact Iso.trans_refl _

end HodgeAtoms.Stack
