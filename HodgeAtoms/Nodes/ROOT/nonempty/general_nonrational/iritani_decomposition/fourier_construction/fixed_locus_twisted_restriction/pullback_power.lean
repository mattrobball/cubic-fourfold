module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_chern_pullback
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

variable {k : Type u} [Field k] {r : ℕ}

/-- The power of the localized Chern cap of a pulled-back bundle commutes with the
localized scalar action and pulls the power of the original operational Chern class back. -/
theorem bigJFixed_pullback_power
    (X X' : AffineEquivariantDMStack k r)
    (f : X'.action.action ⟶ X.action.action)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (j : ℕ) :
    let c : equivariantOperationalChowRing X :=
      ⟨(equivariantChowChernClass X E j).val,
        Algebra.subset_adjoin (Set.mem_iUnion_of_mem (j : ℤ)
          (SetLike.mem_coe.mpr (equivariantChowChernClass X E j).property))⟩
    let L : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X'.stack X'.action).X :=
      stackFiniteLocallyFree_pullback
        (stackActionQuotientMap (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))
          X'.stack X.stack X'.action X.action f).left E
    ∀ (n : ℕ) (a : Localization (equivariantChowDenominators.{u} r))
      (x : LocalizedEquivariantChow X') (y : equivariantChowTotalModule X'),
      a • x = LocalizedEquivariantChow.tmul X' 1 y →
      a • ((localizedEquivariantChernCap X' L j ^ n) x) =
        LocalizedEquivariantChow.tmul X' 1
          (equivariantOpCap X' (equivariantOpPullback f (c ^ n)) y) := by
  intro c L n a x y h
  let c' : equivariantOperationalChowRing X' :=
    ⟨(equivariantChowChernClass X' L j).val,
      Algebra.subset_adjoin (Set.mem_iUnion_of_mem (j : ℤ)
        (SetLike.mem_coe.mpr (equivariantChowChernClass X' L j).property))⟩
  have hpull : equivariantOpPullback f c = c' :=
    equivariantOpPullback_equivariantChowChernClass X X' f E j
  have hpow : c' ^ n = equivariantOpPullback f (c ^ n) := by
    rw [← hpull, map_pow (equivariantOpPullback f) c n]
  have hcap : (localizedEquivariantChernCap X' L j ^ n) x =
      localizedEquivariantChowCap X' (equivariantOpPullback f (c ^ n)) x := by
    rw [localizedEquivariantChernCap_eq X' L j]
    change ((localizedEquivariantChowCap X' c') ^ n) x =
      localizedEquivariantChowCap X' (equivariantOpPullback f (c ^ n)) x
    rw [← localizedEquivariantChowCap_pow X' c' n, hpow]
  rw [← localizedEquivariantChowCap_tmul X' (equivariantOpPullback f (c ^ n)) 1 y]
  rw [← h]
  rw [map_smul]
  rw [hcap]

end HodgeAtoms
