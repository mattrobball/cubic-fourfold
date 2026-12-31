module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_tangent_cotangent_dual_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.sum_at_arity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.CategoryTheory.MarkovCategory.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.Topology.Category.Profinite.Nobeling.ZeroLimit

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Classical MonoidalCategory DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

/-- On a homology class represented by a genus-zero stable map of numerical class `q`, the
Kronecker pairing with `c₁(T_Y)` is the numerical tangent degree of `q`. -/
theorem tangentFirstChern_eq_numerical_of_represented
    (Y : SmoothProjectiveComplexVariety) (N : ℕ) [SmoothOfRelativeDimension N Y.structureMap]
    (q : effectiveNumericalCurveClasses Y.structureMap)
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over q) :
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
    letI : SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension N Y.structureMap)
    (tangentFirstChernClass Y.over N).2.2 β =
      numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) N q := by
  let : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
  let : Smooth (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth Y.structureMap)
  let : SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension N Y.structureMap)
  let : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
  let X := TopCat.of (ComplexPoint Y.over)
  let : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  obtain ⟨n, f, hf⟩ := hβ
  let tangent := (FiniteLocallyFreeSheaf.relativeDifferentials ℂ Y.over.left).dual
  let tangentRank : FiniteLocallyFreeSheaf.FixedRank Y.over.left N :=
    ⟨tangent, (FiniteLocallyFreeSheaf.isConstantRank_iff tangent N).2
      (actualTangentCotangentDualRank Y.over N)⟩
  let detT := (FiniteLocallyFreeSheaf.determinant Y.over.left N).obj tangentRank
  let Kinv : InvertibleSheaf Y.scheme :=
    ⟨(ihom (canonicalSheaf Y.over N)).obj (SheafOfModules.unit Y.scheme.ringCatSheaf),
      (determinant_tangent_iso_dual_canonical Y.over N).2⟩
  have hIso : detT.obj ≅ Kinv.obj := by
    dsimp only [detT, tangentRank, tangent, Kinv]
    rw [FiniteLocallyFreeSheaf.determinant_obj_obj, FiniteLocallyFreeSheaf.dual_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    exact (determinant_tangent_iso_dual_canonical Y.over N).1.some
  let z := markedMapPointImageCycle Y.structureMap f.toStableMap.obj
  have hcycle : oneCyclePairing Y.structureMap detT z =
      oneCyclePairing Y.structureMap Kinv z := by
    let zFree := Finsupp.toFreeAddCommGroup (curveEquivalence Y.scheme z)
    rw [_root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing_eq, _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing_eq]
    change FreeAddCommGroup.lift _ zFree = FreeAddCommGroup.lift _ zFree
    apply congrArg (fun degree => FreeAddCommGroup.lift degree zFree)
    funext x
    let rep := exists_integral_curve_representative Y.structureMap x.1 x.2
    let : (Classical.choose rep).Over (Spec (.of ℂ)) :=
      Classical.choose (Classical.choose_spec rep)
    apply InvertibleSheaf.eulerDegree_congr ℂ
    simpa only [InvertibleSheaf.pullback_obj_obj] using
      (Scheme.Modules.pullback _).mapIso hIso
  have hpair := stableMapPointImageCycle_pairing Y.over N Kinv f
  calc
    (tangentFirstChernClass Y.over N).2.2 β =
        oneCyclePairing Y.structureMap Kinv z := by
      let B := ModuleCat.of ℤ ℤ
      let : Subsingleton (Linear ℤ (ModuleCat.{0} ℤ)) := ⟨by
        rintro ⟨_, _, _⟩ ⟨_, _, _⟩
        congr
        exact Subsingleton.elim _ _⟩
      have hKronecker (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ))
          (c₁ : @TopCat.singularCohomology _ _ _ _ B ℤ _ L₁ B X 2)
          (c₂ : @TopCat.singularCohomology _ _ _ _ B ℤ _ L₂ B X 2)
          (hc : HEq c₁ c₂) :
          (@TopCat.singularKronecker _ _ _ _ B B X ℤ _ L₁ 2 c₁).hom
              (IntegralKronecker.homologyComparison X 2 β) =
            (@TopCat.singularKronecker _ _ _ _ B B X ℤ _ L₂ 2 c₂).hom
              (IntegralKronecker.homologyComparison X 2 β) := by
        cases Subsingleton.elim L₁ L₂
        cases hc
        rfl
      refine Eq.trans ?_ hpair.symm
      rw [IntegralKronecker.pairing_eq_singularKronecker]
      dsimp only [tangentFirstChernClass]
      apply hKronecker
      rfl
    _ = oneCyclePairing Y.structureMap detT z := hcycle.symm
    _ = degreeOnNumericalQuotient Y.structureMap detT (QuotientAddGroup.mk z) := rfl
    _ = numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) N q :=
      congrArg (degreeOnNumericalQuotient Y.structureMap detT) hf

/-- The dimension constraint for numerical correlators: a nonzero numerical genus-zero primary
correlator of homogeneous classes has total degree `2 (N + c₁(T_Y)·q + n - 3)`. -/
theorem numericalPrimaryCorrelator_degree
    (Y : SmoothProjectiveComplexVariety) (N : ℕ) [SmoothOfRelativeDimension N Y.structureMap]
    (n : ℕ) (q : effectiveNumericalCurveClasses Y.structureMap)
    (deg : Fin n → ℕ)
    (α : ∀ t, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)))
    (hne : numericalPrimaryCorrelator Y n q (fun t => DirectSum.of
      (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg t) (α t)) ≠ 0) :
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
    letI : SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension N Y.structureMap)
    ((∑ t, deg t : ℕ) : ℤ) =
      2 * ((N : ℤ) + numericalTangentFirstChernDegree (k := ℂ) (X := Y.over.left) N q +
        (n : ℤ) - 3) := by
  let : IsProper (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Y.structureMap)
  let : Smooth (Y.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (Smooth Y.structureMap)
  let : SmoothOfRelativeDimension N (Y.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension N Y.structureMap)
  let hFinite := representedStableMapHomologyClassesAtArity_finite Y n q
  rw [numericalPrimaryCorrelator_eq_sum_atArity Y n q hFinite.toFinset
    (fun _ => Set.Finite.mem_toFinset hFinite)] at hne
  obtain ⟨β, hβ, hβne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hrep := representedStableMapHomologyClassesAtArity_subset Y.over n q
    ((Set.Finite.mem_toFinset hFinite).mp hβ)
  have hdegree : ((∑ t, deg t : ℕ) : ℤ) = 2 * Stack.gwVirtualDimension Y n β := by
    by_contra h
    exact hβne (primaryCorrelator_eq_zero_of_homogeneous_degree Y n β deg α h)
  simpa only [Stack.gwVirtualDimension_eq Y N n β,
    tangentFirstChern_eq_numerical_of_represented Y N q β hrep] using hdegree

end HodgeAtoms
