module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The inverse-image identification on each sheafified étale representable,
viewed in presheaves. It is constructed together with the Čech augmentation. -/
def relativeCechLiftIdentification {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X) :
    ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj ≅
        relativeCechEtalePullbackRepresentable hS f hf a V) :=
  (relativeCotangentAugmentationData hS f hf a hX).liftIdentification

/-- The identification turns the inverse image of a morphism of étale
representables into postcomposition of lifts, and identifies the adjoint
transpose of the structure map with pullback of functions along those lifts. -/
theorem relativeCechLiftIdentification_spec {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let J := etaleTopology X.toSchPseudofunctor
    let K := SimplicialSpaceEtaleSite.topology D
    let O := structureSheafCommRing X.toSchPseudofunctor
    let R := SimplicialSpaceEtaleSite.structureSheaf D
    let ε := relativeCotangentAugmentation hS f hf a hX
    let e := relativeCechLiftIdentification hS f hf a hX
    (∀ {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        (k : V ⟶ W) (U : SimplicialSpaceEtaleSite D) (p : relativeCechEtaleLift hS f hf a U V),
      (e W).hom.app (op U)
        ((ε.geometric.L.map ((presheafToSheaf J (Type (u + 1))).map (yoneda.map k))).hom.app
          (op U) ((e V).inv.app (op U) p)) =
        relativeCechEtaleLiftPostcompose hS f hf a hX k p) ∧
    (∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (U : SimplicialSpaceEtaleSite D) (p : relativeCechEtaleLift hS f hf a U V)
        (s : globalFunctions V.V.obj),
      let F := sheafCompose J (forget CommRingCat.{u + 1})
      let G := sheafCompose K (forget CommRingCat.{u + 1})
      let β := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv
        O R ε.structureMap
      let s' : ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) ⟶
          ε.geometric.R.obj (G.obj R) :=
        ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
          (yonedaEquiv.symm ((F.map β).hom.app (op V)
            ((toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op V) s)))
      ((ε.geometric.adj.homEquiv _ _).symm s').hom.app (op U) ((e V).inv.app (op U) p) =
        (toSheafify K (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
          commRingUniverseLift.{0, u + 1})).app (op U)
          (ULift.up (globalFunctionsMap p.liftedMap.hom s))) := by
  let d := relativeCotangentAugmentationData hS f hf a hX
  exact ⟨d.postcompose, d.structureMap_app⟩

end HodgeAtoms.Stack
