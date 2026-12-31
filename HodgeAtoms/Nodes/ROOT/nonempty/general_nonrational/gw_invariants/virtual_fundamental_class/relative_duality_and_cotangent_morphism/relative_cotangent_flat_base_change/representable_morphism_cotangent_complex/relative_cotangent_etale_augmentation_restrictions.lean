module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation.restrict

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

local notation "Lift" => relativeCechEtaleLift hS f hf a
set_option quotPrecheck false in
local notation "restrictLift" =>
  (fun {U W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))} (r : U ⟶ W) {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (k : Lift W V) =>
    relativeCechEtaleLift.restrict hS f hf a r (V := V)
      (relativeCechEtaleAugmentationNaturality hS f hf a r) k)

/-- Restriction of an étale representable along the Čech augmentation
is a presheaf: its restrictions respect identities and composition. -/
@[blueprint "relative_cotangent_etale_augmentation_restrictions"]
theorem relativeCechEtaleLiftRestrict_functorial (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (∀ (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))) (k : Lift U V), restrictLift (𝟙 U) k = k) ∧
    (∀ {U W Z : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))} (r : U ⟶ W) (s : W ⟶ Z) (k : Lift Z V),
      restrictLift (r ≫ s) k = restrictLift r (restrictLift s k)) := by
  exact ⟨relativeCechEtaleLiftRestrict_id hS f hf a V, relativeCechEtaleLiftRestrict_comp hS f hf a V⟩

/-- The inverse image presheaf of an étale representable, before identifying the
sheafified construction with pullback along the ringed augmentation. -/
def relativeCechEtalePullbackRepresentable (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))ᵒᵖ ⥤ Type (u + 1) where
  obj U := Lift U.unop V
  map r := ↾(restrictLift r.unop)
  map_id U := by
    ext k
    exact (relativeCechEtaleLiftRestrict_functorial hS f hf a V).1 U.unop k
  map_comp r s := by
    ext k
    exact (relativeCechEtaleLiftRestrict_functorial hS f hf a V).2 s.unop r.unop k

end HodgeAtoms.Stack
