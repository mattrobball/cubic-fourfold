module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_scheme_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_postcompose_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For an open immersion of schemes `ι : U ⟶ S` and a fibrewise equivalence `e : h_S ⟶ X`, the
composite `h_U ⟶ h_S ⟶ X` is a representable open immersion. -/
@[blueprint "birational_alg_space.scheme_open_from_projection.open_immersion_scheme_equiv"]
theorem representableOpenImmersion_schemeOpen_vcomp_equiv {U S : Scheme.{u}}
    {X : StackInGroupoids.{u}} (ι : U ⟶ S) [IsOpenImmersion ι]
    (e : StackInGroupoids.Hom (schemeStack S) X) (he : e.IsFiberwiseEquiv) :
    representableOpenImmersion X.toSchPseudofunctor (schemeStack U).toSchPseudofunctor
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp e) := by
  let j : StackInGroupoids.Hom (schemeStack U) (schemeStack S) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)
  have hι : representableOpenImmersion (schemeStack S).toSchPseudofunctor
      (schemeStack U).toSchPseudofunctor j := representableOpenImmersion_schemeMap ι
  exact representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right j hι e he

end HodgeAtoms.Stack
