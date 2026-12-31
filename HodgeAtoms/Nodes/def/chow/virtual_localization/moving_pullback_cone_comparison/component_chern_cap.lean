module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_virtual_class.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

variable {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)

local notation "Gmₛ" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Tₛ" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
local notation "Fₛ" => (D.fixed.toStackOver)
local notation "hFₛ" => (D.inclusion.isDM.1)
local notation "Wₛ" => (R.moving.weights)
local notation "aₛ" => (trivialDmStackGroupAction Tₛ D.inclusion.stack)

/-- The moving pullback of the virtual class of one connected component of the ambient stack to one
connected component of the fixed stack is the cap of the fixed virtual class of that component with
the top Chern class of the degree-one moving bundle. -/
theorem movingPullback_component_eq_chernCap
    (N₀ N₁ : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))) D.fixed.stack D.fixed.action).X)
    (hN₀ : IsDescendedMovingCoefficient R 0 N₀) (hN₁ : IsDescendedMovingCoefficient R (-1) N₁) :
  ∀ (C : RelativeDmCotangentPresentation (Fₛ).toBase)
    (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Tₛ).X hFₛ aₛ ((Wₛ).summand 1)
      (groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ) (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Tₛ Fₛ hFₛ) (smallEtaleHasDerivedCategory _)),
    IsEquivariantDerivedHom hFₛ aₛ d R.moving.descent ((Wₛ).split 1).i →
    ∀ (Y : AffineEquivariantDMStack k 1) (b : Y.action.action ⟶ D.fixed.action.action)
      (c : ConnectedComponents (StackPoints D.fixed.toStackOver.X))
      (hb : IsStackConnectedComponentInclusion
        (coherentActionUnderlyingMap Gmₛ Y.stack Y.action D.fixed.stack D.fixed.action b).left c)
      (vF : ℤ) (y : EquivariantChowGroup Y vF)
      (_ : IsRestrictedTruncatedVirtualClass D.fixed Tₛ
        (splitTorusOverSpecIso k (ULift (Fin 1))).inv aₛ C (fixedObstructionArrow R C) d Y b vF y)
      (Z : AffineEquivariantDMStack k 1) (g : Z.action.action ⟶ D.ambient.action.action)
      (c' : ConnectedComponents (StackPoints D.ambient.toStackOver.X))
      (_ : IsStackConnectedComponentInclusion
        (coherentActionUnderlyingMap Gmₛ Z.stack Z.action D.ambient.stack D.ambient.action g).left c')
      (hg : IsProperMorphismDMStacks Z.isDM D.ambient.isDM
        (coherentActionUnderlyingMap Gmₛ Z.stack Z.action D.ambient.stack D.ambient.action g))
      (_ : Set.range (stackPointsMap (coherentActionUnderlyingMap Gmₛ Y.stack
          Y.action D.ambient.stack D.ambient.action (b ≫ D.equivariantInclusion)).left) ⊆
        Set.range (stackPointsMap (coherentActionUnderlyingMap Gmₛ Z.stack
          Z.action D.ambient.stack D.ambient.action g).left))
      (vX : ℤ) (z : EquivariantChowGroup Z vX)
      (_ : IsRestrictedTruncatedVirtualClass D.ambient D.torus.val D.isogeny D.action
        D.theory.presentation D.theory.phi D.theory.descent Z g vX z)
      (q' : StackConormalSurjection
        (equivariantQuotientMap Y D.ambient (b ≫ D.equivariantInclusion))
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y D.fixed b) N₀))
      (s₀ s₁ : ℕ)
      (hs₀ : ∀ x, ∀ t : x.base, ((stackFiniteLocallyFree_pullback
        (equivariantQuotientMap Y D.fixed b) N₀).pullback x).rank t = s₀)
      (_ : ∀ x, ∀ t : x.base, ((stackFiniteLocallyFree_pullback
        (equivariantQuotientMap Y D.fixed b) N₁).pullback x).rank t = s₁),
      let cc := equivariantChowChernClass Y
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y D.fixed b) N₁) s₁
      DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Y j) (vX - (s₀ : ℤ))
        (conormalSurjectionPullback (b ≫ D.equivariantInclusion)
          (isClosedImmersion_coherentActionUnderlyingMap_comp b D.equivariantInclusion
            (isStackConnectedComponentInclusion_isClosedImmersion hb) D.inclusion.closed)
          q' s₀ hs₀ vX (equivariantChowPushforward Z D.ambient g hg vX z)) =
      equivariantOpCap Y ⟨cc.val, equivariantOperationalChowClass_mem_ring Y s₁ cc⟩
        (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Y j) vF y) := by
  intro C d hequiv Y b c hb vF y hy Z g c' hc' hg hrange vX z hz q' s₀ s₁ hs₀ hs₁
  obtain ⟨y₁, y₀, jY, B, HB, hjY, rfl, hB, hyval⟩ :=
    (isRestrictedTruncatedVirtualClass_iff ..).mp hy
  obtain ⟨x₁, x₀, jZ, A, HA, hjZ, rfl, hA, hzval⟩ :=
    (isRestrictedTruncatedVirtualClass_iff ..).mp hz
  have split := exists_stage_splitting R N₀ N₁ hN₀ hN₁ C d hequiv Y b c hb Z g c' hc' hrange
    y₁ y₀ jY B hB x₁ x₀ jZ A hA
  exact conormalPullback_virtualClass_eq_chernCap (b ≫ D.equivariantInclusion) _ g c' hc' hg q'
    _ s₀ s₁ hs₀ hs₁ hjZ hjY A HA B HB split z hzval y hyval

end HodgeAtoms
