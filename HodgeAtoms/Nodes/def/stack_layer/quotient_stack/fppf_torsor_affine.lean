module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent

/-!
# An fppf torsor under an affine group scheme is affine

Stacks Project, tags 04UV and 0497.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- If `π : E ⟶ T` is an fppf `G`-torsor in `Over S` with `G` affine over `S`, then the
underlying morphism of schemes `π.left` is affine. -/
@[blueprint "def.stack_layer.quotient_stack.fppf_torsor_affine"]
theorem fppfTorsor_isAffineHom {G T E : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ T) [IsFppfGTorsor (G := G) π] [IsAffineHom G.hom] :
    IsAffineHom π.left := by
  have hπ : γ[G, E] ≫ π = snd G E ≫ π := IsFppfGTorsor.actOver
  have : IsIso (fppfTorsorMap π hπ) := IsFppfGTorsor.isTorsorIso
  have key : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsAffineHom f],
      IsAffineHom (pullback.snd f g) := fun f g _ =>
    MorphismProperty.of_isPullback (P := (@IsAffineHom : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback f g) inferInstance
  have : IsAffineHom (snd G E).left := key G.hom E.hom
  have hself : IsAffineHom (pullback.snd π.left π.left) := by
    have heq : pullback.snd π.left π.left
        = inv (fppfTorsorMap π hπ) ≫ (snd G E).left := by
      rw [← fppfTorsorMap_snd π hπ]
      simp
    rw [heq]
    infer_instance
  have := IsFppfGTorsor.isFlat (G := G) (π := π)
  have := IsFppfGTorsor.isSurjective (G := G) (π := π)
  have := IsFppfGTorsor.locallyOfFinitePresentation (G := G) (π := π)
  have : MorphismProperty.DescendsAlong (@IsAffineHom : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
      (@IsAffineHom)
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @IsAffineHom) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (f := π.left) (g := π.left) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hself

end HodgeAtoms.Stack
