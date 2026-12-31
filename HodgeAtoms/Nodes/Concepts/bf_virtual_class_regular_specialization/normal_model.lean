module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normal_square
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
import StacksFrontier.AlgebraicGeometry.NormalProperModel.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Scheme
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry (IsNormalScheme)

namespace HodgeAtoms.Stack

/-- A locally finite type integral chart has a finite normal model dominating
it, and this model is unchanged over every nonempty normal open. -/
theorem regularSpecialization_normalModel {K : Type} [Field K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (p : X ⟶ Spec (.of K))
    [LocallyOfFiniteType p] :
    ∃ (Y : Scheme.{0}) (n : Y ⟶ X), AlgebraicGeometry.IsIntegral Y ∧ IsNormalScheme Y ∧
      IsFinite n ∧ IsDominant n ∧ Stacks.AlgebraicGeometry.IsBirational n ∧
      ∀ U : X.Opens, (U : Set X).Nonempty → IsNormalScheme U →
        Dense (n ⁻¹ᵁ U : Set Y) ∧ IsIso (n ∣_ U) := by
  have hc := Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_locallyOfFiniteType K p
  let Y := Stacks.AlgebraicGeometry.Scheme.normalizationScheme X hc
  let n : Y ⟶ X := Stacks.AlgebraicGeometry.normalizationOverField K p
  have hy := Stacks.AlgebraicGeometry.Scheme.isIntegral_normalizationScheme X hc
  have hn := Stacks.AlgebraicGeometry.Scheme.isNormal_normalizationScheme X hc
  have dom : IsDominant n := Stacks.AlgebraicGeometry.isDominant_normalizationOverField K p
  refine ⟨Y, n, hy, ⟨hn.stalk_isDomain, hn.stalk_normal⟩,
    Stacks.AlgebraicGeometry.isFinite_normalizationOverField K p, dom,
    Stacks.AlgebraicGeometry.Scheme.isBirational_normalization X hc, ?_⟩
  intro U hu hnormal
  exact ⟨n.dense_preimage_of_isDominant hu,
    Stacks.AlgebraicGeometry.Scheme.isIso_normalization_restrict_of_isNormal X hc U
      ⟨hnormal.isDomain_stalk, hnormal.isIntegrallyClosed_stalk⟩⟩

end HodgeAtoms.Stack
