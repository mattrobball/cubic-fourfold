module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_nilpotent
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.pullback_chernClass_isNilpotent
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_unit
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.main
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

universe u
variable {k : Type u} [Field k] {r : ℕ}
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators r)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
/-- A common nonzero twist of two bundles with nilpotent positive caps has paired inverses. -/
theorem bigJFixed_match_euler_of_nilpotent (X Y : AffineEquivariantDMStack k r)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) X.stack X.action).X)
    (W : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) Y.stack Y.action).X)
    (d : ℕ) (χ : ULift.{u} (Fin r) →₀ ℤ)
    (hχ : χ ≠ 0)
    (hv : ∀ x, ∀ t : x.base, (V.pullback x).rank t = d)
    (hw : ∀ x, ∀ t : x.base, (W.pullback x).rank t = d)
    (hn : ∀ j, 1 ≤ j → IsNilpotent (localizedEquivariantChernCap X V j))
    (hn' : ∀ j, 1 ≤ j → IsNilpotent (localizedEquivariantChernCap Y W j)) :
    ∀ A : Subalgebra Λ (Cap X × Cap Y),
      (∀ j ≤ d, (localizedEquivariantChernCap X V j, localizedEquivariantChernCap Y W j) ∈ A) →
      ∃ (x : (Cap X)ˣ) (y : (Cap Y)ˣ),
        ↑x = localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ) ∧
        ↑y = localizedEquivariantChowCap Y (characterWeightEulerFactor Y W d χ) ∧
        (↑x⁻¹, ↑y⁻¹) ∈ A := by
  intro A h
  let c : Λ := algebraMap (EquivariantChowCoefficients.{u} r) Λ
    (equivariantChowCharacterGenerator χ)
  have hc : IsUnit c := isUnit_algebraMap_characterGenerator hχ
  exact bigJFixed_match_unit A (c ^ d) (hc.pow d) _ _ (bigJFixed_match_euler X Y V W d χ A h)
    (bigJFixed_euler_nilpotent X V d χ hv hn) (bigJFixed_euler_nilpotent Y W d χ hw hn')
end HodgeAtoms
