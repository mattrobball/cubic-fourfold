module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_virtual_normal
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
import all HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
import all HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
import all HodgeAtoms.Nodes.Concepts.moving_weight_euler_ratio
import all HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "GTor" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "WTor" k:max r:max => splitTorusOver (Spec (CommRingCat.of k)) (ULift (Fin r))
variable {k : Type u} [Field k] {r : ℕ} {F : FppfSliceStack (Spec (CommRingCat.of k))}
  (hF : IsSeparatedDMFiniteType (OnBase F))
  {E : DerivedCategory (DifferentialStackModules (OnBase F).X)} {desc : _}
  (V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
    (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
    (trivialDmStackGroupAction (WTor k r) F)
    (groupSchemeActionProduct_isDeligneMumford (WTor k r) (OnBase F) hF.1)
    (groupSchemeActionTriple_isDeligneMumford (WTor k r) (OnBase F) hF.1) E desc)

/-- The two moving Euler operators give a correction of any localized class
on a connected stack with a trivially acting torus. -/
theorem restrictedMovingEulerCorrection_exists
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (hV : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l))
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 (GTor k r)) F F
      (trivialCoherentAction (yonedaGrp.obj (GTor k r)) F.val) (𝟙 _) d)
    (y : LocalizedEquivariantChow (trivialEquivariantDMStack F hF r)) :
    ∃ x, RestrictedMovingEulerCorrection r F hF E desc (trivialEquivariantDMStack F hF r)
      (trivialActionQuotientProjection (GTor k r) F d hd).left y x := by
  obtain ⟨N₀⟩ := movingWeightBundlePresentation_exists hF V 0
  obtain ⟨N₁⟩ := movingWeightBundlePresentation_exists hF V (-1)
  have h₀ := movingBundle_topChernCap_isUnit F hF N₀ hd
  have h₁ := movingBundle_topChernCap_isUnit F hF N₁ hd
  rw [movingBundle_topChernCap_eq_movingWeightEulerCap hF V 0 N₀ hd,
    Module.End.isUnit_iff] at h₀
  rw [movingBundle_topChernCap_eq_movingWeightEulerCap hF V (-1) N₁ hd,
    Module.End.isUnit_iff] at h₁
  obtain ⟨t, ht⟩ := h₀.2 y
  exact ⟨_, V, hV, N₁, N₀, h₀, h₁, t, ht, rfl⟩

end HodgeAtoms
