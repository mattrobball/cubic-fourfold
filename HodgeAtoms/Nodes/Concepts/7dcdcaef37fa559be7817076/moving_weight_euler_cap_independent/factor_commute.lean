module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.coefficient_map.chern
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.commute_cap

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Tgrp" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

universe u

/-- The localized caps of two character-weight Euler factors commute when the two bundles have
constant rank. -/
theorem commute_localizedEquivariantChowCap_characterWeightEulerFactor
    {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (V W : StackFiniteLocallyFreeModule
      (stackActionQuotient (Tgrp k r) X.stack X.action).X)
    {rV rW : ℕ}
    (hV : ∀ (x : (stackActionQuotient (Tgrp k r) X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (V.pullback x).rank t = rV)
    (hW : ∀ (x : (stackActionQuotient (Tgrp k r) X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (W.pullback x).rank t = rW)
    (d e : ℕ) (χ ψ : ULift.{u} (Fin r) →₀ ℤ) :
    Commute (localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ))
      (localizedEquivariantChowCap X (characterWeightEulerFactor X W e ψ)) := by
  classical
  have hscalar : ∀ (c : EquivariantChowCoefficients.{u} r)
      (f : Module.End (Localization (equivariantChowDenominators.{u} r))
        (LocalizedEquivariantChow X)),
      Commute (localizedEquivariantChowCap X (equivariantChowCoefficientMap X c)) f := by
    intro c f
    rw [Commute]
    apply LinearMap.ext
    intro z
    change localizedEquivariantChowCap X (equivariantChowCoefficientMap X c) (f z) =
      f (localizedEquivariantChowCap X (equivariantChowCoefficientMap X c) z)
    rw [localizedEquivariantChowCap_coefficientMap, localizedEquivariantChowCap_coefficientMap]
    exact (f.map_smul _ _).symm
  have hcapFactor : ∀ (V : StackFiniteLocallyFreeModule
        (stackActionQuotient (Tgrp k r) X.stack X.action).X)
      (m : ℕ) (χ : ULift.{u} (Fin r) →₀ ℤ),
      localizedEquivariantChowCap X (characterWeightEulerFactor X V m χ) =
        ∑ j ∈ Finset.range (m + 1),
          (localizedEquivariantChernCap X V j) *
            (localizedEquivariantChowCap X
              (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ))) ^ (m - j) := by
    intro V m χ
    have hfactor : characterWeightEulerFactor X V m χ =
        (Finset.range (m + 1)).sum (fun j =>
          equivariantChowHomogeneousOperation X (j : ℤ) (equivariantChowChernClass X V j) *
            (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)) ^ (m - j)) := by
      rfl
    rw [hfactor, localizedEquivariantChowCap_finset_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [localizedEquivariantChowCap_mul, localizedEquivariantChowCap_pow]
    congr 1
    rw [localizedEquivariantChowCap_homogeneousOperation, ← localizedEquivariantChernCap_eq]
  rw [hcapFactor V d χ, hcapFactor W e ψ]
  apply Commute.sum_left
  intro j hj
  apply Commute.sum_right
  intro l hl
  let A := localizedEquivariantChowCap X
    (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ))
  let B := localizedEquivariantChowCap X
    (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator ψ))
  have hCD : Commute (localizedEquivariantChernCap X V j)
      (localizedEquivariantChernCap X W l) :=
    commute_localizedEquivariantChernCap X V W hV hW j l
  have hAD : Commute A (localizedEquivariantChernCap X W l) :=
    hscalar (equivariantChowCharacterGenerator χ) (localizedEquivariantChernCap X W l)
  have hCB : Commute (localizedEquivariantChernCap X V j) B :=
    (hscalar (equivariantChowCharacterGenerator ψ) (localizedEquivariantChernCap X V j)).symm
  have hAB : Commute A B :=
    hscalar (equivariantChowCharacterGenerator χ) B
  have hCD_left : Commute
      (localizedEquivariantChernCap X V j * A ^ (d - j))
      (localizedEquivariantChernCap X W l) :=
    hCD.mul_left (hAD.pow_left (d - j))
  have hCD_right : Commute
      (localizedEquivariantChernCap X V j * A ^ (d - j)) (B ^ (e - l)) :=
    (hCB.pow_right (e - l)).mul_left (hAB.pow_pow (d - j) (e - l))
  exact hCD_left.mul_right hCD_right

/-- Character-weight Euler factors are equal when the bundles have isomorphic carriers and the
degrees agree. -/
theorem characterWeightEulerFactor_eq_of_carrierIso
    {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (V W : StackFiniteLocallyFreeModule
      (stackActionQuotient (Tgrp k r) X.stack X.action).X)
    {d e : ℕ} (hde : d = e)
    (hVW : Nonempty (V.carrier ≅ W.carrier))
    (χ : ULift.{u} (Fin r) →₀ ℤ) :
    characterWeightEulerFactor X V d χ = characterWeightEulerFactor X W e χ := by
  subst hde
  have hchern : ∀ j, equivariantChowChernClass X V j = equivariantChowChernClass X W j :=
    fun j => equivariantChowChernClass_eq_of_carrierIso X hVW j
  have h1 : characterWeightEulerFactor X V d χ =
      (Finset.range (d + 1)).sum (fun j =>
        equivariantChowHomogeneousOperation X (j : ℤ) (equivariantChowChernClass X V j) *
          (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)) ^ (d - j)) := by
    rfl
  have h2 : characterWeightEulerFactor X W d χ =
      (Finset.range (d + 1)).sum (fun j =>
        equivariantChowHomogeneousOperation X (j : ℤ) (equivariantChowChernClass X W j) *
          (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)) ^ (d - j)) := by
    rfl
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro j _
  rw [hchern j]

end HodgeAtoms.Stack
