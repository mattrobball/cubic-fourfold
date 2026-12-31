module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Geometric morphisms of sheaf topoi

A geometric morphism `GeometricMorphism J K` is an adjunction
`L ⊣ R` between sheaf categories `Sheaf J (Type w)` and `Sheaf K (Type w)`
whose left adjoint preserves finite limits, together with the identity,
composition, and adjunction-compatible invertible 2-morphisms assembled
from Mathlib's identity/composite adjunctions and finite-limit instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Functor

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]

/-- A geometric morphism of sheaf topoi: inverse image `L`, direct image `R`,
an adjunction `L ⊣ R`, and finite-limit preservation by `L`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data"]
structure GeometricMorphism (J : GrothendieckTopology C) (K : GrothendieckTopology D) where
  L : Sheaf J (Type w) ⥤ Sheaf K (Type w)
  R : Sheaf K (Type w) ⥤ Sheaf J (Type w)
  adj : L ⊣ R
  [preservesFiniteLimits : PreservesFiniteLimits L]

namespace GeometricMorphism






end GeometricMorphism
