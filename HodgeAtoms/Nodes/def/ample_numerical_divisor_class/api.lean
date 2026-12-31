module

public import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class
import all HodgeAtoms.Nodes.«def».ample_numerical_divisor_class

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

universe u

namespace HodgeAtoms.NumericalDivisorClass

variable {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [IsProper f]

/-- The numerical divisor class of an invertible sheaf. -/
noncomputable def mk (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) :
    NumericalDivisorClass f :=
  Quotient.mk (numericalDivisorSetoid f) L

/-- The numerical divisor class `mk f L` is the quotient class of `L` modulo numerical
equivalence. -/
theorem mk_def (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) :
    mk f L = Quotient.mk (numericalDivisorSetoid f) L := by
  rfl

/-- Two representatives define the same class exactly when their degrees agree on every
one-cycle. -/
theorem mk_eq_mk_iff {L L' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y} :
    mk f L = mk f L' ↔ ∀ z, oneCyclePairing f L z = oneCyclePairing f L' z := by
  change Quotient.mk (numericalDivisorSetoid f) L = Quotient.mk (numericalDivisorSetoid f) L' ↔ _
  exact ⟨fun h => congrFun (Quotient.exact h), fun h => Quotient.sound (funext h)⟩

/-- To prove a proposition about a numerical divisor class, prove it on every representative. -/
@[elab_as_elim]
theorem inductionOn {P : NumericalDivisorClass f → Prop} (ω : NumericalDivisorClass f)
    (h : ∀ L, P (mk f L)) : P ω := by
  exact Quotient.inductionOn ω h

/-- The descended function takes its original value at a representative. -/
@[simp]
theorem lift_mk {β : Sort*} (g : TauCeti.AlgebraicGeometry.InvertibleSheaf Y → β)
    (hg : ∀ L L', (∀ z, oneCyclePairing f L z = oneCyclePairing f L' z) → g L = g L')
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) :
    lift f g hg (mk f L) = g L := by
  rfl

/-- Descend a function of two invertible sheaves that respects numerical equivalence in each
argument. -/
noncomputable def lift₂ {β : Sort*}
    (g : TauCeti.AlgebraicGeometry.InvertibleSheaf Y →
      TauCeti.AlgebraicGeometry.InvertibleSheaf Y → β)
    (hg : ∀ L₁ L₁' L₂ L₂',
      (∀ z, oneCyclePairing f L₁ z = oneCyclePairing f L₁' z) →
      (∀ z, oneCyclePairing f L₂ z = oneCyclePairing f L₂' z) →
      g L₁ L₂ = g L₁' L₂') :
    NumericalDivisorClass f → NumericalDivisorClass f → β :=
  Quotient.lift₂ g (fun L₁ L₂ L₁' L₂' h₁ h₂ => hg L₁ L₁' L₂ L₂' (congrFun h₁) (congrFun h₂))

/-- The descended binary function takes its original value at a pair of representatives. -/
@[simp]
theorem lift₂_mk_mk {β : Sort*}
    (g : TauCeti.AlgebraicGeometry.InvertibleSheaf Y →
      TauCeti.AlgebraicGeometry.InvertibleSheaf Y → β)
    (hg : ∀ L₁ L₁' L₂ L₂',
      (∀ z, oneCyclePairing f L₁ z = oneCyclePairing f L₁' z) →
      (∀ z, oneCyclePairing f L₂ z = oneCyclePairing f L₂' z) →
      g L₁ L₂ = g L₁' L₂')
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) :
    lift₂ f g hg (mk f L₁) (mk f L₂) = g L₁ L₂ := by
  rfl

/-- The curve pairing of a representative's class is the representative's degree on numerical
curve classes. -/
@[simp]
theorem curvePairing_mk (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) :
    curvePairing f (mk f L) = degreeOnNumericalQuotient f L := by
  rfl

/-- The curve pairing of the class of an ample invertible sheaf, viewed in ℝ, is its
single-summand ample curve energy with coefficient 1. -/
theorem curvePairing_mk_eq_ampleCurveEnergy
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (hA : HodgeAtoms.IsAmple Y A)
    (α : oneCycleGroup Y ⧸
      (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
        (oneCyclePairing f L).ker)) :
    ((curvePairing f (mk f A) α : ℤ) : ℝ) =
      ampleCurveEnergy f
        { count := 1
          count_pos := Nat.one_pos
          lineBundle := fun _ => A
          lineBundle_ample := fun _ => hA
          coefficient := fun _ => 1
          coefficient_pos := fun _ => zero_lt_one } α := by
  exact curvePairing_eq_ampleCurveEnergy f A hA α

end HodgeAtoms.NumericalDivisorClass
