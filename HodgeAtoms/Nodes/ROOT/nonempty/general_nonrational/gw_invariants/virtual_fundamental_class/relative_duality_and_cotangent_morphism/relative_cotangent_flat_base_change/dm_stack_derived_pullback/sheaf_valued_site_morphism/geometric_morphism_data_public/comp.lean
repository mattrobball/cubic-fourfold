module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Sites.Sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data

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


namespace GeometricMorphism

variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}


variable {B : Type w} [Category.{w} B]

/-- Composite of geometric morphisms: `L_f ⋙ L_g`, `R_g ⋙ R_f`, and `Adjunction.comp`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data.composition"]
def comp {H : GrothendieckTopology B} (f : GeometricMorphism J K) (g : GeometricMorphism K H) :
    GeometricMorphism J H :=
  haveI := f.preservesFiniteLimits
  haveI := g.preservesFiniteLimits
  { L := f.L ⋙ g.L
    R := g.R ⋙ f.R
    adj := f.adj.comp g.adj }


end GeometricMorphism
