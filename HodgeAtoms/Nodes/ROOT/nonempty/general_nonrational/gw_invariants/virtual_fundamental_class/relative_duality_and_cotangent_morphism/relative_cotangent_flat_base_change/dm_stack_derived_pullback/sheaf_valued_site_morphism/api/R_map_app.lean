module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism_public.f_u

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w

namespace HodgeAtoms.Stack

/-- The direct image of `f_u` acts on sections by postcomposition. -/
theorem f_u_R_map_app
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ Sheaf K (Type w))
    {_ : HasBinaryProducts C} {_ : HasPullbacks C}
    {_ : PreservesLimitsOfShape (Discrete WalkingPair) u}
    {_ : PreservesLimitsOfShape WalkingCospan u}
    (h_sieve : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    {_ : Epi (Sigma.desc fun c : C => terminal.from (u.obj c))}
    {G H : Sheaf K (Type w)} (c : G ⟶ H) (V : C) (t : u.obj V ⟶ G) :
    ((f_u J K u h_sieve).R.map c).hom.app (op V) t = (t ≫ c : u.obj V ⟶ H) := by
  rfl

end HodgeAtoms.Stack
