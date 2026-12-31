module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.curve_cycle_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
public noncomputable section
open AlgebraicTopology.Singular


open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Pt" => Spec (CommRingCat.of ℂ)


local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "H₂[" Y "]" => IntegralSingularHomology 2 (ComplexPoint (Y).over)
attribute [local instance high] SubMulAction.mulAction

/-- For a Seidel variety with continuous action on the original target, let three integral homology classes s, a, b have respective base projections the fundamental class, zero, zero. Suppose one weight-k lift carries s into the Borel generated subgroup with numerical class z, and every such lift carries a and b into that subgroup with classes p and q. If a genus-zero stable map over the complex point represents s+a+b, some effective numerical class is a section class of p+q+z. -/
@[blueprint "HodgeAtoms.seidelSectionOfSum"]
theorem seidelSectionOfSum {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (s a b : H₂[E.variety])
    (z p q : EquivariantNumericalCurveGroup Y.over) :
  let P := Over.mk (ProjectiveSpace.toBase (Fin 2) Pt)
  letI : SmoothOfRelativeDimension 1 P.hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective P.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace P.left := projective_line_connected
  let π : C(ComplexPoint E.variety.over, ComplexPoint P) :=
    (⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
      ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
      C(_, ComplexPoint P)).comp
        ((seidelProjection k (ComplexPoint Y.over)).comp E.points.symm.toContinuousMap)
  (∃ (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
      (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val),
      homologyMap ℤ 2 (TopCat.ofHom π) (IntegralKronecker.homologyComparison _ 2 s) =
        (Classical.choose (integral_complex_fundamental_class 1 P) :
          Homology ℤ (TopCat.of (ComplexPoint P)) 2) ∧
      ∃ hc : homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 s) ∈
          borelGeneratedCurveSubgroup Y.over,
        (QuotientAddGroup.mk ⟨_, hc⟩ : EquivariantNumericalCurveGroup Y.over) = z) →
  (homologyMap ℤ 2 (TopCat.ofHom π) (IntegralKronecker.homologyComparison _ 2 a) = 0 ∧
    ∀ (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
      (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val), ∃ hc : homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 a) ∈
          borelGeneratedCurveSubgroup Y.over,
        (QuotientAddGroup.mk ⟨_, hc⟩ : EquivariantNumericalCurveGroup Y.over) = p) →
  (homologyMap ℤ 2 (TopCat.ofHom π) (IntegralKronecker.homologyComparison _ 2 b) = 0 ∧
    ∀ (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
      (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val), ∃ hc : homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 b) ∈
          borelGeneratedCurveSubgroup Y.over,
        (QuotientAddGroup.mk ⟨_, hc⟩ : EquivariantNumericalCurveGroup Y.over) = q) →
  letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  ∀ (n : ℕ) (_ : Stack.GenusZeroStableMap E.variety.over n (s + a + b) pt₀),
    ∃ ε, E.IsSectionClass ε (p + q + z) := by
  letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  refine fun hs ha hb n f => ?_
  obtain ⟨φ, hφ, hπ, hz, ez⟩ := hs
  obtain ⟨hp, ep⟩ := ha.2 φ hφ
  obtain ⟨hq, eq⟩ := hb.2 φ hφ
  let ε : effectiveNumericalCurveClasses E.variety.structureMap :=
    ⟨_, markedMapPointImageCycle_mem_effective E.variety.structureMap n f.toStableMap.obj⟩
  have hm := representedStableMapHomologyClassesAtArity_subset E.variety.over n ε
    ((mem_representedStableMapHomologyClassesAtArity E.variety.over n ε (s+a+b)).mpr ⟨f,rfl⟩)
  refine ⟨ε, φ, hφ, s+a+b, hm, ?_, ?_⟩
  · rw [map_add, map_add, map_add, map_add, ha.1, hb.1, add_zero, add_zero]
    exact hπ
  · rw [map_add, map_add, map_add, map_add]
    refine ⟨add_mem (add_mem hz hp) hq, ?_⟩
    rw [← ep, ← eq, ← ez]
    change (QuotientAddGroup.mk (⟨_, hz⟩ + ⟨_, hp⟩ + ⟨_, hq⟩ :
      ↥(borelGeneratedCurveSubgroup Y.over)) : EquivariantNumericalCurveGroup Y.over) = _
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add]
    abel

end HodgeAtoms
