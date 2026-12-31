module

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
public import Mathlib.Algebra.Algebra.Prod
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.commute_cap
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.tensor_torusCharacterLine_topChernCap_isUnit

public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
open Stack

universe u
variable {k : Type u} [Field k] {r : ℕ}
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators r)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)

/-- Subtracting the leading character power from a twisted Euler factor
leaves a nilpotent when the ordinary positive Chern caps are nilpotent. -/
theorem bigJFixed_euler_nilpotent (X : AffineEquivariantDMStack k r)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) X.stack X.action).X)
    (d : ℕ) (χ : ULift.{u} (Fin r) →₀ ℤ)
    (hv : ∀ x, ∀ t : x.base, (V.pullback x).rank t = d)
    (hn : ∀ j, 1 ≤ j → IsNilpotent (localizedEquivariantChernCap X V j)) :
    let c : Λ := algebraMap (EquivariantChowCoefficients.{u} r) Λ
      (equivariantChowCharacterGenerator χ)
    IsNilpotent (localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ) -
      algebraMap Λ (Cap X) (c ^ d)) := by
  intro c
  have expansion (Z : AffineEquivariantDMStack k r)
      (E : StackFiniteLocallyFreeModule (stackActionQuotient
        (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) Z.stack Z.action).X) :
      localizedEquivariantChowCap Z (characterWeightEulerFactor Z E d χ) =
        ∑ j ∈ Finset.range (d+1), localizedEquivariantChernCap Z E j *
          (algebraMap Λ (Cap Z) c) ^ (d-j) := by
    unfold characterWeightEulerFactor
    rw [localizedEquivariantChowCap_finset_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hc : localizedEquivariantChowCap Z
        (equivariantChowCoefficientMap Z (equivariantChowCharacterGenerator χ)) =
        algebraMap Λ (Cap Z) c :=
      LinearMap.ext fun z => localizedEquivariantChowCap_coefficientMap Z _ z
    rw [localizedEquivariantChowCap_mul, localizedEquivariantChowCap_pow,
      localizedEquivariantChowCap_homogeneousOperation, localizedEquivariantChernCap_eq, hc]
  rw [expansion, Finset.sum_range_succ', localizedEquivariantChernCap_zero X V d hv,
    Nat.sub_zero, one_mul, map_pow, add_sub_cancel_right]
  refine Commute.isNilpotent_sum ?_ ?_
  · intro i _
    rw [← map_pow]
    exact (Algebra.commute_algebraMap_right _ _).isNilpotent_mul_right (hn _ (Nat.succ_pos i))
  · intro i j _ _
    apply Commute.mul_left
    · apply Commute.mul_right
      · exact commute_localizedEquivariantChernCap X V V hv hv _ _
      · exact (Algebra.commute_algebraMap_right c _).pow_right _
    · exact (Algebra.commute_algebraMap_left c _).pow_left _

end HodgeAtoms
