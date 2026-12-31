module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_proper_pushforward
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.first_chern_chow_operation_unit_eq_zero
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Projection formula with a comparison isomorphism: if the pullback of an invertible sheaf
`L` on `Y` along a proper morphism `p : X → Y` is isomorphic to an invertible sheaf `N` on `X`,
then `c₁(L) ∩ p_*α = p_*(c₁(N) ∩ α)`. -/
theorem firstChern_push_of_iso
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L)
    (N : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    (hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) N)
    (e : Nonempty (rationalSectionPullbackTarget p.left hX.1 hY.1 L ≅ N))
    (m : ℤ) (z : rationalChowGroup X.X m) :
    @firstChernChowOperation K _ Y hY L hL m (chowProperPushforward K m hX hY p hp z) =
      chowProperPushforward K (m - 1) hX hY p hp
        (@firstChernChowOperation K _ X hX N hN m z) := by
  obtain ⟨e⟩ := e
  have hInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget p.left hX.1 hY.1 L) :=
    isInvertible_rationalSectionPullbackTarget p.left hX.1 hY.1 L hL
  rw [@firstChow_properPushforward K _ X Y hX hY p hp L hL m z]
  exact congrArg (fun f => chowProperPushforward K (m - 1) hX hY p hp (f z))
    (@firstChernChowOperation_iso K _ X hX
      (rationalSectionPullbackTarget p.left hX.1 hY.1 L) N hInv hN e m)

/-- The first Chern operation of an invertible sheaf pulls back to zero through a proper
pushforward when its pullback along the section is trivial. -/
theorem firstChern_push_eq_zero
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    (hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L)
    (e : Nonempty (rationalSectionPullbackTarget p.left hX.1 hY.1 L ≅
      SheafOfModules.unit (structureSheaf X.X.toSchPseudofunctor)))
    (m : ℤ) (z : rationalChowGroup X.X m) :
    @firstChernChowOperation K _ Y hY L hL m (chowProperPushforward K m hX hY p hp z) = 0 := by
  obtain ⟨e⟩ := e
  have hInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget p.left hX.1 hY.1 L) :=
    isInvertible_rationalSectionPullbackTarget p.left hX.1 hY.1 L hL
  have hN : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor)
      (SheafOfModules.unit (structureSheaf X.X.toSchPseudofunctor)) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso
      (M := rationalSectionPullbackTarget p.left hX.1 hY.1 L)
      (N := SheafOfModules.unit (structureSheaf X.X.toSchPseudofunctor))
      (h := hInv) e
  rw [@firstChern_push_of_iso K _ X Y hX hY p hp L hL
    (SheafOfModules.unit (structureSheaf X.X.toSchPseudofunctor)) hN ⟨e⟩ m z]
  rw [@firstChernChowOperation_unit_eq_zero K _ X hX hN m z]
  exact map_zero (chowProperPushforward K (m - 1) hX hY p hp)

end HodgeAtoms.Stack
