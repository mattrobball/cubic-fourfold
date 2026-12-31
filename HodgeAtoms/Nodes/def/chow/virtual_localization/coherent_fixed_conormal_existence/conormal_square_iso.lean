module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.base_change_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.group_square_flat
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.Concepts.two_cartesian_square_cancellation
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks.of_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api

/-!
# Conormal base change along the unit square and along the projection of the triple product
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The conormal base change along a square whose horizontal maps are identities is an
isomorphism, for every 2-cell. -/
theorem isIso_dmConormalBaseChange_of_eq_id {F X : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (i : StackInGroupoids.Hom F X)
    (hi : IsClosedImmersion i) {q : StackInGroupoids.Hom F F} {q₀ : StackInGroupoids.Hom X X}
    (e : q = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (e₀ : q₀ = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (c : Cell(F, X; q.vcomp i, i.vcomp q₀)) :
    IsIso (dmConormalBaseChange hF hX hF hX i q₀ q i c) := by
  subst e e₀
  exact isIso_of_isDmConormalBaseChange hF hX hF hX i _ _ i c hi
    (isFlatMorphismDMStacks_of_isRepresentableWith _ identity_isRepresentableWith_flat)
    (isTwoCartesianWithCell_of_isFiberwiseEquiv (StackInGroupoids.Hom.isFiberwiseEquiv_id F)
      (StackInGroupoids.Hom.isFiberwiseEquiv_id X)) _
    (dmConormalBaseChange_spec hF hX hF hX i _ _ i c)

/-- A 2-Cartesian square with prescribed sides is 2-Cartesian with its own cell. -/
private theorem isTwoCartesianWithCell_of_squareAt {F X F' X' : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
    {g : StackInGroupoids.Hom F' F} {i' : StackInGroupoids.Hom F' X'}
    (sq : TwoCartesianSquareAt i f g i') (c : Cell(F', X; g.vcomp i, i'.vcomp f))
    (hc : cartesianSquareCell sq = c) : IsTwoCartesianWithCell i f g i' c :=
  IsTwoCartesianWithCell.of_square sq.square sq.apex_eq sq.fst_heq sq.snd_heq
    ((TwoCartesianSquareAt.comm_heq sq).symm.trans
      (heq_of_eq ((cartesianSquareCell_eq_comm sq).symm.trans hc)))

/-- The product `(G × G) × F` is the base change of `F ⟶ S` along `G × G ⟶ S`, with the first
projection read through `(G × G) × X`. -/
private theorem isTwoCartesian_tripActionProductMap {S : Scheme.{u}} (G : Grp (Over S))
    {F X : FppfSliceStack S} (i : StackOver.Hom (OnBase F) (OnBase X)) :
    IsTwoCartesian (A := tripDom (S := S) (G := G.X) (OnBase F).toBase) (B := (OnBase F).X)
      (C := gSq (S := S) (G := G.X)) (D := schemeStack S)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X)) (OnBase F).toBase)
      ((tripActionProductMap G i).vcomp (tripFst (S := S) (G := G.X) (OnBase X).toBase))
      (OnBase F).toBase (gSqToS (S := S) (G := G.X)) :=
  isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot (tripActionProductMap_fstIso G i).symm
    (Iso.refl _)
    (isTwoCartesian_swap (isTwoCartesian_snd_fst (gSqToS (S := S) (G := G.X)) (OnBase F).toBase)))

/-- The conormal base change along the projections `(G × G) × F ⟶ F` and `(G × G) × X ⟶ X` is an
isomorphism, for every 2-cell. -/
theorem isIso_dmConormalBaseChange_tripActionProductMap {S : Scheme.{u}} {G : Grp (Over S)}
    [Flat G.X.hom] {F X : FppfSliceStack S} (i : StackOver.Hom (OnBase F) (OnBase X))
    (hi : IsClosedImmersion i.left)
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGGF : IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase F).toBase))
    (hGGX : IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase X).toBase))
    {q : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (OnBase F).toBase) (OnBase F).X}
    {q₀ : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (OnBase X).toBase) (OnBase X).X}
    (e : q = TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
      (OnBase F).toBase)
    (e₀ : q₀ = TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
      (OnBase X).toBase)
    (c : Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, (OnBase X).X;
      q.vcomp i.left, (tripActionProductMap G i).vcomp q₀)) :
    IsIso (dmConormalBaseChange hF hX hGGF hGGX i.left q₀ q (tripActionProductMap G i) c) := by
  subst e e₀
  obtain ⟨sq, hsq⟩ := exists_squareAt_of_outer
    (A := tripDom (S := S) (G := G.X) (OnBase F).toBase)
    (B := tripDom (S := S) (G := G.X) (OnBase X).toBase) (X := (OnBase F).X) (Y := (OnBase X).X)
    (D := gSq (S := S) (G := G.X)) _ (tripActionProductMap G i) i.left _
    (tripFst (S := S) (G := G.X) (OnBase X).toBase) (OnBase X).toBase (gSqToS (S := S) (G := G.X))
    (isTwoCartesian_snd_fst (gSqToS (S := S) (G := G.X)) (OnBase X).toBase) _ rfl
    (OnBase F).toBase i.w (isTwoCartesian_tripActionProductMap G i) c
  exact isIso_of_isDmConormalBaseChange hF hX hGGF hGGX i.left _ _ (tripActionProductMap G i) c hi
    (isFlatMorphismDMStacks_of_isRepresentableWith
      (X := tripDom (S := S) (G := G.X) (OnBase X).toBase) _
      (twoFibreProductSnd_isRepresentableWith (gSqToS (S := S) (G := G.X)) (OnBase X).toBase
        (gSqToS_flat ‹_›)))
    (isTwoCartesianWithCell_of_squareAt sq c hsq) _
    (dmConormalBaseChange_spec hF hX hGGF hGGX i.left _ _ (tripActionProductMap G i) c)

end HodgeAtoms
