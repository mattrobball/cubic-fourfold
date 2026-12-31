module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.full_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_class
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.fixed_arrow
public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_term_unpack
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.euler_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.fixed_arrow_restriction

/-!
# The obstruction class of a component and its localization term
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

/-- The absolute localization term `x` of a component is the class `y` of a full obstruction theory
lifting the restricted weight-zero arrow, corrected by the Euler classes of the moving bundles. -/
theorem MovingBundleResolution.exists_restrictedObstructionClass {k : Type} [Field k]
    {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)
    (φ : D.theory.E ⟶ D.theory.presentation.cotangentObject D.space.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack)
    (hφ : D.IsFullArrow φ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (t : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.fixed.action.action)
    (a : (trivialEquivariantDMStack F hF 1).action.action ⟶ D.ambient.action.action)
    (ha : t ≫ D.equivariantInclusion ≅ a)
    (hp : IsProperMorphismDMStacks hF D.fixed.isDM (D.mapToFixed F hF t))
    (desc : D.DescentOn F hF a) (hdesc : D.IsRestrictedDescentOn F hF a desc)
    (x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1))
    (hx : AbsoluteRestrictedVirtualLocalizationTerm 1 F hF D.space.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      (D.mapToAmbient F hF a) D.theory.presentation φ desc (trivialEquivariantDMStack F hF 1) x)
    (C : RelativeDmCotangentPresentation D.fixed.toStackOver.toBase)
    (N₁ : StackFiniteLocallyFreeModule (stackActionQuotient
      Tor(k, 1) D.fixed.stack D.fixed.action).X)
    (hN₁ : IsDescendedMovingCoefficient R (-1) N₁) :
    ∃ y, IsRestrictedObstructionClass 1 D.inclusion.stack D.inclusion.isDM C (R.fixedArrow C)
        F hF t y ∧
      localizedRankwiseTopChernCap D.fixed N₁
          (localizedEquivariantChowPushforward (trivialEquivariantDMStack F hF 1) D.fixed t hp y) =
        localizedRankwiseTopChernCap D.fixed
          (DescendedMovingBundle_spec R ▸ descendedMovingBundleChoice R).bundle
          (localizedEquivariantChowPushforward (trivialEquivariantDMStack F hF 1) D.fixed t hp x) := by
  refine (bigJFixed_fixed_arrow_unpacked 1 F hF
    D.space.isDM.1 (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
    (D.mapToAmbient F hF a) D.theory.presentation φ desc x hx).elim fun hB h => ?_
  refine h.elim fun cellF h => ?_
  refine h.elim fun C' h => ?_
  refine h.elim fun W h => ?_
  refine h.elim fun P h => ?_
  refine h.elim fun h₀ h => ?_
  refine h.elim fun h₁ h => ?_
  refine h.elim fun r₁ h => ?_
  refine h.elim fun r₀ h => ?_
  refine h.elim fun H h => ?_
  refine h.elim fun e h => ?_
  refine h.elim fun he h => ?_
  refine h.elim fun d' h => ?_
  refine h.elim fun hd' hm => ?_
  have cellt : ((D.mapToFixed F hF t).left ≫ D.fixed.toStackOver.toBase :
        (OnBase F).X.toSchPseudofunctor ⟶
          (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅
      (OnBase F).toBase ≫ 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor :=
    eqToIso (Over.w (D.mapToFixed F hF t)) ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor (OnBase F).toBase).symm
  refine Exists.elim (R.exists_fixedArrow_restriction φ hφ F hF t a ha desc hdesc W C C' cellF cellt) fun κ hκ => ?_
  have hlift := liftsTruncatedArrow_of_twoTerm D.inclusion.isDM.1 hF.1
    (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
    (D.mapToFixed F hF t).left cellt C C' (R.fixedArrow C) P _ κ hκ h₀ h₁
  have heuler := R.euler_restriction F hF t a ha desc hdesc hp N₁ hN₁ d' hd' _ x hm
  exact ⟨_, isRestrictedObstructionClass_iff.mpr ⟨cellt, _, r₁, r₀, H, hlift,
      isLiftedVirtualClass_iff.mpr ⟨e, he, rfl⟩⟩, heuler⟩

end HodgeAtoms
