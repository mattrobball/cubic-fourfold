module

public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
public import Mathlib.Algebra.Algebra.Prod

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

/-- Twisting both matched bundles by the same character preserves membership
in the algebra of paired cap operators. -/
theorem bigJFixed_match_euler (X Y : AffineEquivariantDMStack k r)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) X.stack X.action).X)
    (W : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) Y.stack Y.action).X)
    (d : ℕ) (χ : ULift.{u} (Fin r) →₀ ℤ)
    (A : Subalgebra Λ (Cap X × Cap Y))
    (h : ∀ j ≤ d, (localizedEquivariantChernCap X V j, localizedEquivariantChernCap Y W j) ∈ A) :
    (localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ),
     localizedEquivariantChowCap Y (characterWeightEulerFactor Y W d χ)) ∈ A := by
  let c : Localization (equivariantChowDenominators.{u} r) := algebraMap (EquivariantChowCoefficients.{u} r) Λ
    (equivariantChowCharacterGenerator χ)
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
  let f := fun j => (localizedEquivariantChernCap X V j, localizedEquivariantChernCap Y W j) *
    (algebraMap Λ (Cap X × Cap Y) c) ^ (d-j)
  have he : (localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ),
      localizedEquivariantChowCap Y (characterWeightEulerFactor Y W d χ)) =
      ∑ j ∈ Finset.range (d+1), f j := by
    apply Prod.ext
    · rw [Prod.fst_sum, expansion X V]
      simp only [f, Prod.fst_mul, Prod.pow_fst]
      rfl
    · rw [Prod.snd_sum, expansion Y W]
      simp only [f, Prod.snd_mul, Prod.pow_snd]
      rfl
  rw [he]
  exact A.sum_mem fun j hj => A.mul_mem (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (A.pow_mem (A.algebraMap_mem c) _)

end HodgeAtoms
