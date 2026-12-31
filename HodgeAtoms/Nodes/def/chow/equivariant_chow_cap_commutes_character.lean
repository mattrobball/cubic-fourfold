module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_proper_cap

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "AH" X:max => (equivariantChowTotalModule X : Type _)

/-- Cap by an operational class at the identity test is the operator at that test. -/
theorem equivariantOpCap_apply_operatorAt (X : AffineEquivariantDMStack k r)
    (d : equivariantOperationalChowRing X) (x : AH X) :
    equivariantOpCap X d x =
      equivariantChowOperatorAt d.val X (𝟙 X.action.action) x := rfl

/-- The coefficient comparison sends a character generator to the first Chern class
of its character line on the equivariant point. This is the defining specification
of the chosen comparison. -/
theorem equivariantChowCoefficientRing_characterGenerator
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    (equivariantChowCoefficientRing (equivariantChowCharacterGenerator χ)).val =
      (equivariantChowChernClass (equivariantChowPoint (k := k) r)
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
            (equivariantChowPoint (k := k) r).action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1).val :=
  Classical.choose_spec (equivariantChowCoefficientRing_exists (k := k) (r := r)) χ

/-- Step 2 (abstract zero-section argument): given a total space `L` over a test
`Z → X` with projection `p` flat of relative dimension one, zero section `s`
proper, the formula `s_* y = -p^*(c₁ y)` for the character operator `c₁`, and
injectivity of `p^*`, every operational class `c` on `X` commutes with `c₁` on
the test `Z`, by naturality of `c` for `p^*` and `s_*`. -/
theorem equivariantChowOperatorAt_commutes_character_of_totSpace
    (X : AffineEquivariantDMStack k r) (c : equivariantOperationalChowRing X)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))))
    (Z : AffineEquivariantDMStack k r) (g : Z.action.action ⟶ X.action.action)
    (L : AffineEquivariantDMStack k r) (p : L.action.action ⟶ Z.action.action)
    (s : Z.action.action ⟶ L.action.action)
    (hpflat : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp L.stack L.action Z.stack Z.action p).left)
    (hpdim : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp L.stack L.action Z.stack Z.action p).left 1)
    (hsproper : IsProperMorphismDMStacks Z.isDM L.isDM
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action L.stack L.action s))
    (hsp : s ≫ p ≅ 𝟙 Z.action.action)
    (hformula : ∀ y : AH Z,
      equivariantChowTotalMap Z L id (equivariantChowPushforward Z L s hsproper) y =
        - equivariantChowTotalFlat L Z p hpflat 1 hpdim
            (equivariantChowOperatorAt
              (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val
              Z g y))
    (hinj : Function.Injective (equivariantChowTotalFlat L Z p hpflat 1 hpdim))
    (y : AH Z) :
    equivariantChowOperatorAt c.val Z g
        (equivariantChowOperatorAt
          (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val Z g y) =
      equivariantChowOperatorAt
          (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val Z g
        (equivariantChowOperatorAt c.val Z g y) := by
  obtain ⟨h1, hproper, hflat, -⟩ := equivariantOperationalChow_isNatural X c
  have heq : equivariantChowOperatorAt c.val Z (s ≫ (p ≫ g)) =
      equivariantChowOperatorAt c.val Z g :=
    h1 Z _ _ ⟨(Bicategory.associator s p g).symm ≪≫ Bicategory.whiskerRightIso hsp g ≪≫
      Bicategory.leftUnitor g⟩
  have h2 : ∀ x : AH Z,
      equivariantChowOperatorAt c.val L (p ≫ g)
          (equivariantChowTotalMap Z L id (equivariantChowPushforward Z L s hsproper) x) =
        equivariantChowTotalMap Z L id (equivariantChowPushforward Z L s hsproper)
          (equivariantChowOperatorAt c.val Z g x) := by
    intro x
    have h := hproper Z L s hsproper (p ≫ g) x
    dsimp only at h
    rwa [heq] at h
  have h3 : ∀ x : AH Z,
      equivariantChowOperatorAt c.val L (p ≫ g)
          (equivariantChowTotalFlat L Z p hpflat 1 hpdim x) =
        equivariantChowTotalFlat L Z p hpflat 1 hpdim
          (equivariantChowOperatorAt c.val Z g x) :=
    fun x => hflat L Z p hpflat 1 hpdim g x
  have e1 := hformula y
  have e2 := hformula (equivariantChowOperatorAt c.val Z g y)
  have e3 := h2 y
  have e4 := h3 (equivariantChowOperatorAt
    (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val Z g y)
  apply hinj
  show equivariantChowTotalFlat L Z p hpflat 1 hpdim
        (equivariantChowOperatorAt c.val Z g
          (equivariantChowOperatorAt
            (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val Z g y)) =
      equivariantChowTotalFlat L Z p hpflat 1 hpdim
        (equivariantChowOperatorAt
          (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)).val Z g
          (equivariantChowOperatorAt c.val Z g y))
  rw [← neg_inj, ← e2, ← e3, e1, map_neg, e4]

end HodgeAtoms.Stack
