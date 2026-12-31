module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)

local notation "SmallRing" => structureSheafCommRing X.toSchPseudofunctor
set_option hygiene false in
set_option quotPrecheck false in
local notation "TotalRing" =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))

/-- The ringed-topos morphism from the total semisimplicial Čech étale topos to the small
étale topos of `X`, determined on representables by lifts along the augmentation and on
functions by the adjoint transpose of its structure map. -/
def relativeCotangentAugmentation : Sheaf.RingedToposMorphism SmallRing TotalRing :=
  (relativeCotangentAugmentationData hS f hf a hX).augmentation

end HodgeAtoms.Stack
