module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An isomorphism of algebraic spaces is an étale morphism. -/
@[blueprint "iso_isEtaleSpaceHom"]
theorem iso_isEtaleSpaceHom {A B : AlgSpace.{u}} (i : A ≅ B) :
    IsEtaleSpaceHom i.hom := by
  refine isEtaleSpaceHom_of_isPullback i.hom (fun T t => ?_)
  refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ i.inv.hom,
    yoneda.map (𝟙 T), ?_, ?_⟩
  · have h : i.inv.hom ≫ i.hom.hom = 𝟙 B.obj := congrArg (fun e : B ⟶ B => e.hom) i.inv_hom_id
    exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc, h]⟩
  · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
      (inferInstance : Etale (𝟙 T))

end HodgeAtoms.Stack
