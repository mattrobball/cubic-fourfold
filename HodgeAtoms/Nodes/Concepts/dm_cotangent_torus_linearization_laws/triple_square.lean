module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.group_square_flat
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares_exist
import HodgeAtoms.Nodes.Concepts.two_cartesian_square_cancellation
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

/-!
# The cotangent comparison of the projections from the triple product

For a flat group scheme `G`, the projections of `(G ×_S G) ×_S X` and `(G ×_S G) ×_S Y` to `X` and
`Y` form a 2-Cartesian square over any `S`-morphism `X ⟶ Y`, and its cotangent comparison is an
isomorphism.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- The triple product of an algebraic stack over `S` is algebraic. -/
@[blueprint "action_triple_product_algebraic"]
theorem tripDom_isAlgebraicStack (Y : StackOver S) (hY : IsAlgebraicStack Y.X) :
    IsAlgebraicStack (tripDom (G := G) Y.toBase) := by
  have hs (T : Scheme.{u}) : IsAlgebraicStack (schemeStack T) :=
    (schemeStack_isDeligneMumford T).isAlgebraicStack
  exact twoFibreProduct_isAlgebraicStack _ _
    (twoFibreProduct_isAlgebraicStack _ _ (hs _) (hs _) (hs _)) (hs _) hY

/-- The cotangent comparison of the projections from the triple products to the factors `X` and
`Y` is an isomorphism. -/
@[blueprint "action_triple_projection_cotangent_iso"]
theorem isIso_cotangentDescent_tripleProjection {X Y : StackOver S}
    {f : StackInGroupoids.Hom X.X Y.X}
    (hf : Pseudofunctor.StrongTrans.vcomp f Y.toBase = X.toBase) (hFlat : Flat G.hom)
    (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
    (hTX : IsDeligneMumford (tripDom (G := G) X.toBase))
    (hTY : IsAlgebraicStack (tripDom (G := G) Y.toBase))
    {k : StackInGroupoids.Hom (tripDom (G := G) X.toBase) (tripDom (G := G) Y.toBase)}
    (hk : Pseudofunctor.StrongTrans.vcomp k (tripFst (G := G) Y.toBase) = tripFst X.toBase)
    (e : Pseudofunctor.StrongTrans.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) X.toBase) f =
      Pseudofunctor.StrongTrans.vcomp k
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) Y.toBase))
    (A : RelativeDmCotangentPresentation f) (C : RelativeDmCotangentPresentation k) :
    IsIso (RelativeDmCotangentDescent hX hTX hY hTY f k
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) X.toBase)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := G)) Y.toBase)
      (eqToIso e) A C).val := by
  refine (exists_squareAt_of_outer (A := tripDom (G := G) X.toBase)
    (B := tripDom (G := G) Y.toBase) (X := X.X) (Y := Y.X) (D := gSq (G := G)) _ k f _
    (tripFst (G := G) Y.toBase) Y.toBase (gSqToS (G := G))
    (isTwoCartesian_snd_fst (gSqToS (G := G)) Y.toBase) (tripFst X.toBase) hk X.toBase hf
    (isTwoCartesian_snd_fst (gSqToS (G := G)) X.toBase) (eqToIso e)).elim fun sq hsq => ?_
  exact isIso_cotangentDescent_of_cartesianSquareAt hX hTX hY hTY f k _ _
    (twoFibreProductSnd_isRepresentableWith (gSqToS (G := G)) Y.toBase (gSqToS_flat hFlat))
    sq _ hsq A C

end HodgeAtoms
