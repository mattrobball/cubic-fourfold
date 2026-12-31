module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
import Mathlib.RingTheory.PicardGroup
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The line bundle degree pairing of `L` descends to the existing numerical curve quotient:
its kernel contains the intersection of the kernels of all line bundle degree pairings. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_rings.degree_on_numerical_quotient"]
noncomputable def degreeOnNumericalQuotient
    {k : Type u} [Field k] {V : Scheme.{u}}
    (f : V ⟶ Spec (.of k)) [IsProper f]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V) :
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V ⧸
      (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A).ker)) →+ ℤ := by
  let φ := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f L
  let K := ⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A).ker
  have hK : K ≤ φ.ker := iInf_le (fun A =>
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A).ker) L
  exact QuotientAddGroup.lift K φ hK

/-- The degree of `L` on a scheme proper over a field, restricted to effective numerical
curve classes and viewed as a real additive energy. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_rings.energy_on_effective_numerical_classes"]
noncomputable def energyOnEffectiveNumericalClasses
    {k : Type u} [Field k] {V : Scheme.{u}}
    (f : V ⟶ Spec (.of k)) [IsProper f]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V) :
    effectiveNumericalCurveClasses f →+ ℝ :=
  { toFun := fun β => Int.cast (degreeOnNumericalQuotient f L β.1)
    map_zero' := by simp [degreeOnNumericalQuotient]
    map_add' := by
      intro β γ
      simp [degreeOnNumericalQuotient] }


end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
