module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_class
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.localized_tmul_sum_pushforward
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.lifts_truncated_arrow_exists_iso

/-!
# The sum of the obstruction classes of the components

The classes of full obstruction theories lifting the restrictions of a truncated arrow to the
components add up to a virtual class of the arrow.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))
local notation "str(" k "," F ")" =>
  (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) : StackOver.Hom (OnBase F) (Base k))

section

variable {k : Type} [Field k] {r : ℕ}
  {L : FppfSliceStack (Spec (CommRingCat.of k))} {hL : IsSeparatedDMFiniteType (OnBase L)}
  {C : RelativeDmCotangentPresentation (OnBase L).toBase}

/-- The pushforwards of restricted obstruction classes of all components add up to a virtual class of
the truncated weight-zero arrow. -/
theorem exists_componentwiseClass_of_restricted
    [Fintype (ConnectedComponents (StackPoints (OnBase L).X))]
    {K : DerivedCategory (DifferentialStackModules (OnBase L).X)}
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, r)).X
      hL.1 (trivialDmStackGroupAction Spl(k, r) L) K
      (groupSchemeActionProduct_isDeligneMumford Spl(k, r) (OnBase L) hL.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, r) (OnBase L) hL.1)
      (smallEtaleHasDerivedCategory _))
    (W : SplitTorusWeightSummandsObjData r L hL.1 K desc)
    (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, r)).X
      hL.1 (trivialDmStackGroupAction Spl(k, r) L) (W.summand 1)
      (groupSchemeActionProduct_isDeligneMumford Spl(k, r) (OnBase L) hL.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, r) (OnBase L) hL.1)
      (smallEtaleHasDerivedCategory _))
    (hd : IsEquivariantDerivedHom hL.1 (trivialDmStackGroupAction Spl(k, r) L) d desc
      (W.split 1).i)
    (φ : W.summand 1 ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject hL.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack))
    (F : ConnectedComponents (StackPoints (OnBase L).X) →
      FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : ∀ c, IsSeparatedDMFiniteType (OnBase (F c)))
    (t : ∀ c, (trivialEquivariantDMStack (F c) (hF c) r).action.action ⟶
      (trivialEquivariantDMStack L hL r).action.action)
    (hcomp : ∀ c, IsStackConnectedComponentInclusion
      (trivialActionMap r L hL (F c) (hF c) (t c)).left c)
    (hp : ∀ c, IsProperMorphismDMStacks (hF c) hL (trivialActionMap r L hL (F c) (hF c) (t c)))
    (y : ∀ c, LocalizedEquivariantChow (trivialEquivariantDMStack (F c) (hF c) r))
    (hy : ∀ c, IsRestrictedObstructionClass r L hL C φ (F c) (hF c) (t c) (y c)) :
    ∃ z, ComponentwiseTruncatedVirtualClass (trivialEquivariantDMStack L hL r) Spl(k, r)
        (splitTorusOverSpecIso k (ULift (Fin r))).inv (trivialDmStackGroupAction Spl(k, r) L)
        C φ d z ∧
      LocalizedEquivariantChow.tmul (trivialEquivariantDMStack L hL r) 1 z =
        ∑ c, localizedEquivariantChowPushforward (trivialEquivariantDMStack (F c) (hF c) r)
          (trivialEquivariantDMStack L hL r) (t c) (hp c) (y c) := by
  choose cell E r₁ r₀ H lifts isClass using fun c => isRestrictedObstructionClass_iff.mp (hy c)
  choose κ hκ using fun c =>
    LiftsTruncatedArrow.exists_iso (f := (OnBase (F c)).toBase) (lifts c)
  choose e he hY using fun c => isLiftedVirtualClass_iff.mp (isClass c)
  exact ⟨_, componentwiseTruncatedVirtualClass_trivialAction r L hL C desc W d hd φ F hF t hcomp hp
      cell (fieldBase_smoothAlgebraicStackOfDimension k) E r₁ r₀ H κ hκ e he,
    localizedTmul_sum_pushforward (fun c => trivialEquivariantDMStack (F c) (hF c) r)
      (trivialEquivariantDMStack L hL r) t hp _ _ y hY⟩

end

end HodgeAtoms
