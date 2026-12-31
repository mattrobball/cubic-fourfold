module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_postcompose_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_sheaf_public.simplicialSpaceEtaleSite_degreeInclusion.api

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- The sheaf-valued functor on `X_et` sending each étale object `V` to the sheaf of lifts on
the total Čech small étale site and each morphism `k : V ⟶ W` to pointwise postcomposition. -/
@[blueprint "relative_cotangent_etale_pullback_functor"]
def relativeCechEtalePullbackFunctor (hX : IsDeligneMumford X) :
    AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤
      Sheaf
        (SimplicialSpaceEtaleSite.topology
          (strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1}
              (C := AlgebraicGeometry.Scheme.{u}) f a.map)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
            (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))
        (Type (u + 1)) where
  obj V := ⟨relativeCechEtalePullbackRepresentable hS f hf a V,
    relativeCechEtalePullbackRepresentable_isSheaf hS f hf a hX V⟩
  map {V W} k := ObjectProperty.homMk
    { app := fun U => TypeCat.ofHom (relativeCechEtaleLiftPostcompose hS f hf a hX k (U := U.unop))
      naturality := fun U₁ U₂ r => ConcreteCategory.hom_ext _ _ fun p =>
        ((relativeCechEtaleLiftPostcompose_natural hS f hf a hX).1 k r.unop p).symm }
  map_id V := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun U =>
    ConcreteCategory.hom_ext _ _ fun p =>
      (relativeCechEtaleLiftPostcompose_natural hS f hf a hX).2.1 V U.unop p
  map_comp {V W Z} k₁ k₂ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun U =>
    ConcreteCategory.hom_ext _ _ fun p =>
      (relativeCechEtaleLiftPostcompose_natural hS f hf a hX).2.2 k₁ k₂ U.unop p

end HodgeAtoms.Stack
