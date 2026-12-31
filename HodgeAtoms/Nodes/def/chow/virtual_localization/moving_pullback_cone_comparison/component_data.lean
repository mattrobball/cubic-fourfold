module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_virtual_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_virtual_class.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family.api
import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class.api
import HodgeAtoms.Nodes.Concepts.is_truncated_equivariant_virtual_class.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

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

/-- A componentwise truncated virtual class is the sum of the pushforwards of virtual classes of all
connected components for the restricted theory. -/
theorem ComponentwiseTruncatedVirtualClass.exists_component
    (x : (equivariantChowTotalModule X : Type _))
    (h : ComponentwiseTruncatedVirtualClass X G ρ action C φ desc x) :
    ∃ (I : Finset (ConnectedComponents (StackPoints X.toStackOver.X)))
      (Z : ConnectedComponents (StackPoints X.toStackOver.X) → AffineEquivariantDMStack k r)
      (a : ∀ c, (Z c).action.action ⟶ X.action.action)
      (hp : ∀ c, IsProperMorphismDMStacks (Z c).isDM X.isDM
        (coherentActionUnderlyingMap (Tor k r) (Z c).stack (Z c).action X.stack X.action (a c)))
      (v : ConnectedComponents (StackPoints X.toStackOver.X) → ℤ)
      (z : ∀ c, EquivariantChowGroup (Z c) (v c)),
      (∀ c, c ∈ I) ∧
      (∀ c, IsStackConnectedComponentInclusion (coherentActionUnderlyingMap (Tor k r)
        (Z c).stack (Z c).action X.stack X.action (a c)).left c) ∧
      (∀ c, IsRestrictedTruncatedVirtualClass X G ρ action C φ desc (Z c) (a c) (v c) (z c)) ∧
      x = ∑ c ∈ I, DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) (v c)
        (equivariantChowPushforward (Z c) X (a c) (hp c) (v c) (z c)) := by
  rw [componentwiseTruncatedVirtualClass_iff] at h
  obtain ⟨I, y, hI, hx, hc⟩ := h
  choose Z a hinc hp az haz CZ cell d hres v z hcls hy using hc
  refine ⟨I, Z, a, hp, v, z, hI, hinc, fun c => ?_, ?_⟩
  · rw [isRestrictedTruncatedVirtualClass_iff]
    obtain ⟨r₁, r₀, hv, i, hi, A, H, hdesc, hval⟩ :=
      (isTruncatedEquivariantVirtualClass_iff (Z c) (az c) (CZ c) _ (d c) (v c) (z c)).mp (hcls c)
    exact ⟨r₁, r₀, i, A, H, hi, by omega,
      (isRestrictedTruncatedFamily_iff ..).mpr ⟨az c, haz c, CZ c, cell c, d c, hres c, hdesc⟩,
      fun b _ _ => hval b⟩
  · rw [hx]
    exact Finset.sum_congr rfl fun c _ => hy c

end HodgeAtoms
