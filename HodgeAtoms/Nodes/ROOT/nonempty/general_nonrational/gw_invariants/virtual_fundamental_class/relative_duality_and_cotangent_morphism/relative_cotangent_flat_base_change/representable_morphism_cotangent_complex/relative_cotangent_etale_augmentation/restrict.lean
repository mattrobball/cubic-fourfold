module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

local notation "Map" => HodgeAtoms.Stack.ofPresheafHom

/-- Restrict a relative Čech étale lift of a fixed étale object by using the given comparison
of the two source augmentations. -/
abbrev relativeCechEtaleLift.restrict {U W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    (r : U ⟶ W) {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (e : relativeCechEtaleObjectAugmentation hS f hf a U ≅
      Map r.hom.left.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a W)
    (k : relativeCechEtaleLift hS f hf a W V) :
    relativeCechEtaleLift hS f hf a U V :=
  let restricted := relativeCechEtaleLiftRestrict hS f hf a r (v := V.v) e
    ⟨k.liftedMap, k.comparison⟩
  relativeCechEtaleLift.mk restricted.1 restricted.2

end HodgeAtoms.Stack
