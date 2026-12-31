module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class
import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class.api

/-!
# The componentwise truncated virtual class from data on every component
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Base" k:max => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))
local notation "Tor" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

variable {k : Type} [Field k] {r : ℕ} (X : AffineEquivariantDMStack k r)
  (G : Grp (Over (Spec (CommRingCat.of k)))) (ρ : Tor k r ⟶ G)
  (action : DmStackGroupAction (G := G.X) X.toStackOver.X X.toStackOver.toBase)
  (C : RelativeDmCotangentPresentation X.toStackOver.toBase)
  {K : DerivedCategory (DifferentialStackModules X.toStackOver.X)}
  (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject X.isDM.1
    (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack))
  (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) G.X X.isDM.1 action K
    (groupSchemeActionProduct_isDeligneMumford G X.toStackOver X.isDM.1) (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford G X.toStackOver X.isDM.1) (smallEtaleHasDerivedCategory _))

/-- If every connected component carries a truncated mixed family for the restricted arrow, the sum of
the pushforwards of the virtual classes of these families is the componentwise truncated class. -/
theorem componentwiseTruncatedVirtualClass_of_components
    [Fintype (ConnectedComponents (StackPoints X.toStackOver.X))]
    (Z : ConnectedComponents (StackPoints X.toStackOver.X) → AffineEquivariantDMStack k r)
    (a : ∀ c, (Z c).action.action ⟶ X.action.action)
    (inc : ∀ c, IsStackConnectedComponentInclusion
      (coherentActionUnderlyingMap (Tor k r) (Z c).stack (Z c).action X.stack X.action (a c)).left c)
    (proper : ∀ c, IsProperMorphismDMStacks (Z c).isDM X.isDM
      (coherentActionUnderlyingMap (Tor k r) (Z c).stack (Z c).action X.stack X.action (a c)))
    (az : ∀ c, DmStackGroupAction (G := (Tor k r).X) (Z c).toStackOver.X (Z c).toStackOver.toBase)
    (real : ∀ c, DmActionRealizesCoherentAction (X := (Z c).stack) (az c) (Z c).action)
    (CZ : ∀ c, RelativeDmCotangentPresentation (Z c).toStackOver.toBase)
    (cell : ∀ c, ((coherentActionUnderlyingMap (Tor k r) (Z c).stack (Z c).action X.stack X.action
        (a c)).left ≫ X.toStackOver.toBase : (Z c).toStackOver.X.toSchPseudofunctor ⟶
          (Base k).X.toSchPseudofunctor) ≅ (Z c).toStackOver.toBase ≫ 𝟙 _)
    (d : ∀ c, EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Tor k r).X (Z c).isDM.1 (az c)
      ((dmStackDerivedPullback (coherentActionUnderlyingMap (Tor k r) (Z c).stack (Z c).action
        X.stack X.action (a c)).left X.isDM.1 (Z c).isDM.1).obj K)
      (groupSchemeActionProduct_isDeligneMumford (Tor k r) (Z c).toStackOver (Z c).isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (Tor k r) (Z c).toStackOver (Z c).isDM.1)
      (smallEtaleHasDerivedCategory _))
    (restr : ∀ c, IsRestrictedActionGroupoidIso
      (coherentActionUnderlyingMap (Tor k r) (Z c).stack (Z c).action X.stack X.action (a c)).left
      (schemeStackMap ρ.hom.hom.left)
      (actFst (G := G.X) X.toStackOver.toBase) (actFst (G := (Tor k r).X) (Z c).toStackOver.toBase)
      (groupSchemeActionProjectionPseudofunctor G.X X.toStackOver) action.smul
      (groupSchemeActionProjectionPseudofunctor (Tor k r).X (Z c).toStackOver) (az c).smul
      X.isDM.1 (Z c).isDM.1 (groupSchemeActionProduct_isDeligneMumford G X.toStackOver X.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford (Tor k r) (Z c).toStackOver (Z c).isDM.1)
      K desc.descentIso (d c).descentIso)
    (v : ConnectedComponents (StackPoints X.toStackOver.X) → ℤ)
    (z : ∀ c, EquivariantChowGroup (Z c) (v c))
    (cls : ∀ c, IsTruncatedEquivariantVirtualClass (Z c) (az c) (CZ c)
      (dmTruncatedPullback (coherentActionUnderlyingMap (Tor k r) (Z c).stack (Z c).action
          X.stack X.action (a c)).left X.isDM.1 (Z c).isDM.1 φ ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map
          (RelativeDmCotangentDescent X.isDM.1 (Z c).isDM.1
            (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
            (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
            X.toStackOver.toBase (Z c).toStackOver.toBase
            (coherentActionUnderlyingMap (Tor k r) (Z c).stack (Z c).action X.stack X.action (a c)).left
            (𝟙 (Base k).X.toSchPseudofunctor) (cell c) C (CZ c)).val)
      (d c) (v c) (z c)) :
    ComponentwiseTruncatedVirtualClass X G ρ action C φ desc
      (∑ c, DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) (v c)
        (equivariantChowPushforward (Z c) X (a c) (proper c) (v c) (z c))) := by
  rw [componentwiseTruncatedVirtualClass_iff]
  refine ⟨Finset.univ, fun c => DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) _
    (equivariantChowPushforward (Z c) X (a c) (proper c) _ (z c)), fun c => Finset.mem_univ c, rfl,
    fun c => ?_⟩
  exact ⟨Z c, a c, inc c, proper c, az c, real c, CZ c, cell c, d c, restr c, v c, z c, cls c,
    rfl⟩

end HodgeAtoms
