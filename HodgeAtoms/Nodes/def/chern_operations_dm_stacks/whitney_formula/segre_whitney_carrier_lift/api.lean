module

public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift
import all HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CarrierLift

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)

theorem etaleMap_schemeMap_eq
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    etaleMap_schemeMap Y hY M N hM hN φ x =
    ((stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY M hM).choose x).inv.hom ≫
      (etaleMap_testModuleMap_exists hY
        (stackFiniteLocallyFree_toEtale_hasRank hY M rM hM)
        (stackFiniteLocallyFree_toEtale_hasRank hY N rN hN)
        φ (projectiveBundlePoint x)).choose ≫
      ((stackProjectiveBundle_testModuleIsoPullback_compatible_exists Y hY N hN).choose x).hom.hom := by
  simp only [etaleMap_schemeMap]

theorem etaleMap_carrierMap_app_eq
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)
    (φ : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale N)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    etaleMap_carrierMap_app Y hY M N hM hN φ x =
    (M.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) ≫
      ((Scheme.Modules.pullback (𝟙 x.base)).map
        (etaleMap_schemeMap Y hY M N hM hN φ x)).val.app (op ⊤) ≫
      (N.pullbackIso x).inv.app (op (Over.mk (𝟙 x))) := by
  rfl

end CarrierLift

end HodgeAtoms.Stack
