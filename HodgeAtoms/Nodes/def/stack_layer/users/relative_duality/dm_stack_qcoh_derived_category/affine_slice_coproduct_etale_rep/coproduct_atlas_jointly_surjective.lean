module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_atlas_jointly_surjective_general

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The étale presentations of the summands of a coproduct of algebraic spaces, composed with
the coproduct inclusions, are jointly surjective after base change to any scheme: every point
of the scheme lies in the range of the representing pullback for some summand. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.coproduct_atlas_jointly_surjective"]
theorem coproductAtlas_jointlySurjective {I : Type u} {T : Scheme.{u}}
    {Z : I → AlgSpace.{u}} {W : AlgSpace.{u}} (ι : ∀ i, Z i ⟶ W)
    (hι : IsColimit (Cofan.mk W ι)) (π : ∀ i, EtalePresentation (Z i).obj)
    (ha : ∀ i, MorphismProperty.presheaf @Etale ((π i).a ≫ (ι i).hom))
    (g : yoneda.obj T ⟶ W.obj) (t : T) :
    ∃ i, t ∈ Set.range ((ha i).rep.snd g) := by
  exact coproductAtlas_jointlySurjective_general ι hι π ha g t

end HodgeAtoms.Stack
