module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.unit_scalar_cancellation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.surface_euler_summands
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.correlator_degree_shift
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory HodgeAtoms.Stack
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Nef degree raising for the restricted quantum Euler operator on a smooth
connected projective surface `S` over `C` with `c_1(T_S)·β ≤ 0` for every
genus-zero stable-map class `β`: `κ_S − u·id` raises cohomological degree
by at least `2`. The proof uses `surfaceEulerSummands` (bulk classes in
degree `4`), `unitScalarCancellation`, and `correlatorDegreeShift`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising"]
theorem nefDegreeRaising
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme)
    (hA : IsAmple S.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces S).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree S p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients S.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of S.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of S.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n))
    (hstable : ∀ (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint S.over)) (T : Over (Spec (.of ℂ))) [LocallyOfFiniteType T.hom]
        (_x : ComplexPoint T),
      Nonempty (GenusZeroStableMap S.over n β T) →
      (tangentFirstChernClass S.over 2).2.2 β ≤ 0) :
    let V := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n
    let R := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses S.structureMap))
      (energyOnEffectiveNumericalClasses S.structureMap A)
    let u : R := TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none)
    let kappa := restrictedQuantumEulerOperator S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    letI : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
    ∀ (k : ℕ) (γ : Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) k),
      (kappa ((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ]
          (1 : R))) - u • ((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ]
          (1 : R)) ∈
      Submodule.span R
        { x : V ⊗[ℂ] R | ∃ (ξ : V) (w : R),
          (∀ (t : ℕ), t < k + 2 →
            DirectSum.component ℂ ℕ
              (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) t ξ = 0) ∧
          x = ξ ⊗ₜ[ℂ] w } := by
  obtain ⟨hdeg4, hbulk4, w0, hEuler, hw⟩ :=
    surfaceEulerSummands S A hA s m hms φ deg hφ hunit hdeg2 hdeg
  have hunitCancel := unitScalarCancellation S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  intro V R u kappa k γ
  letI : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
  have hsmul : ∀ (v : V) (r : R), r • (v ⊗ₜ[ℂ] (1 : R)) = v ⊗ₜ[ℂ] r := by
    intro v r
    change (TensorProduct.comm ℂ R V) (r • (TensorProduct.comm ℂ R V).symm (v ⊗ₜ[ℂ] (1 : R)))
      = v ⊗ₜ[ℂ] r
    rw [TensorProduct.comm_symm_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      TensorProduct.comm_tmul]
  have hkappadef : kappa = restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
      (restrictedEulerClass S A s m φ deg) := rfl
  have hdecomp : kappa (((DirectSum.lof ℂ ℕ
        (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) =
      restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
        (((DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) 2)
          (complexifiedTangentChernClass S)) ⊗ₜ[ℂ] (1 : R))
        (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) +
      restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
        (((DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) 0)
          (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint S.over)))) ⊗ₜ[ℂ]
          TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none))
        (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) +
      restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e w0
        (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) := by
    rw [hkappadef, hEuler]
    simp only [map_add, LinearMap.add_apply]
  have hmid : restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
        (((DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) 0)
          (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint S.over)))) ⊗ₜ[ℂ]
          TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none))
        (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) =
      u • (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) := by
    have hunitEq : (((DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) 0)
          (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint S.over)))) ⊗ₜ[ℂ]
          TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none)) =
        u • (((DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) 0)
          (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint S.over)))) ⊗ₜ[ℂ] (1 : R)) :=
      (hsmul _ u).symm
    rw [hunitEq]
    exact hunitCancel _
  have hXmem : (((DirectSum.lof ℂ ℕ
        (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) ∈
      Submodule.span R { x : V ⊗[ℂ] R | ∃ (γp : Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) k) (w : R),
          x = (DirectSum.lof ℂ ℕ
            (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γp) ⊗ₜ[ℂ] w } :=
    Submodule.subset_span ⟨γ, 1, rfl⟩
  obtain ⟨_, _, _, _, h5c1⟩ := correlatorDegreeShift S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    hdeg4 hstable k γ 1 (Or.inl rfl) (complexifiedTangentChernClass S)
  have hc1mem : restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
        (((DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) 2)
          (complexifiedTangentChernClass S)) ⊗ₜ[ℂ] (1 : R))
        (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) ∈
      Submodule.span R { x : V ⊗[ℂ] R | ∃ (ξ : V) (w : R),
          (∀ (t : ℕ), t < k + 2 →
            DirectSum.component ℂ ℕ
              (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) t ξ = 0) ∧
          x = ξ ⊗ₜ[ℂ] w } :=
    h5c1 _ hXmem
  have hsum : restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e w0
        (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) =
      -∑ i : {i : Fin (s + 1) // m < i.val},
        ((TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some i)) : R) •
          restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
            ((restrictedBulkInsertion S s φ i.1) ⊗ₜ[ℂ] (1 : R))
            (((DirectSum.lof ℂ ℕ
              (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R)))) := by
    rw [hw]
    simp only [map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    have htEq : ((restrictedBulkInsertion S s φ i.1) ⊗ₜ[ℂ]
        (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some i)) : R)) =
        (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X (some i)) : R) •
          ((restrictedBulkInsertion S s φ i.1) ⊗ₜ[ℂ] (1 : R)) := (hsmul _ _).symm
    rw [htEq, map_smul, LinearMap.smul_apply]
  have hwmem : restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e w0
        (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) ∈
      Submodule.span R { x : V ⊗[ℂ] R | ∃ (ξ : V) (w : R),
          (∀ (t : ℕ), t < k + 2 →
            DirectSum.component ℂ ℕ
              (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) t ξ = 0) ∧
          x = ξ ⊗ₜ[ℂ] w } := by
    rw [hsum]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro i _
    obtain ⟨a, ha⟩ := hbulk4 i.1 i.2
    obtain ⟨_, _, _, _, h5i⟩ := correlatorDegreeShift S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
      hdeg4 hstable k γ 2 (Or.inr rfl) a
    have hbulk : restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
          ((restrictedBulkInsertion S s φ i.1) ⊗ₜ[ℂ] (1 : R))
          (((DirectSum.lof ℂ ℕ
            (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) =
        restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
          (((DirectSum.lof ℂ ℕ
            (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) 4 a)) ⊗ₜ[ℂ] (1 : R))
          (((DirectSum.lof ℂ ℕ
            (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) := by
      have ha' : restrictedBulkInsertion S s φ i.1 =
          DirectSum.lof ℂ ℕ
            (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) 4 a := ha
      rw [ha']
    rw [hbulk]
    exact Submodule.smul_mem _ _ (h5i _ hXmem)
  rw [hdecomp, hmid]
  have heq : (restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
        (((DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) 2)
          (complexifiedTangentChernClass S)) ⊗ₜ[ℂ] (1 : R))
        (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) +
      u • (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) +
      restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e w0
        (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) -
      u • (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R)))) =
      restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
        (((DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) 2)
          (complexifiedTangentChernClass S)) ⊗ₜ[ℂ] (1 : R))
        (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) +
      restrictedProduct S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e w0
        (((DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k γ) ⊗ₜ[ℂ] (1 : R))) := by abel
  rw [heq]
  exact Submodule.add_mem _ hc1mem hwmem

end HodgeAtoms
