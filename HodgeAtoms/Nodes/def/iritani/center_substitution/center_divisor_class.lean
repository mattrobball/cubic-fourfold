module

public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_relations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.api
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
import HodgeAtoms.Nodes.«def».iritani.master_center_normal_first_chern
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.numerical.ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.stable_map_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing (oneCyclePairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group (oneCycleGroup)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open scoped DirectSum TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The first property of the branch-shift witness: at every Fourier index the branch
shift is the complex scalar `hScalar r j` times the degree-2 inclusion of the complex image
of the rational class `ρ`. -/
theorem masterCenterBranchShift_eq_hScalar_smul
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    [SmoothOfRelativeDimension (masterCenterNormalData X I r hr codimension).2.2.1
      (masterCenterNormalData X I r hr codimension).1.over.hom]
    [T2Space (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)]
    [SecondCountableTopology (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)]
    (j : Fin (r - 1)) :
    masterCenterBranchShift X I r hr codimension j =
      hScalar r j.val • (DirectSum.map (rationalToComplexCohomology
        (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)))
          (DirectSum.of _ 2 ((integralCoefficientMap (TopCat.of
            (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)) 2).hom
            ((cochainModelComparison ℤ (TopCat.of
              (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)) 2).hom
              (algebraicLineBundleFirstChernClass
                (masterCenterNormalData X I r hr codimension).1.over
                (masterCenterNormalData X I r hr codimension).2.2.1
                ((FiniteLocallyFreeSheaf.determinant
                  (masterCenterNormalData X I r hr codimension).1.scheme r).obj
                  (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1))))) :
        OrdinaryCohomologyRing (ComplexPoint
          (masterCenterNormalData X I r hr codimension).1.over) ℂ) := by
  classical
  rw [masterCenterBranchShift_def]
  dsimp only []
  rw [fourierInitialConstants.eq_def]
  dsimp only []
  rw [HodgeAtoms.algebraicVectorBundleFirstChernClass_def]
  set Ttop := TopCat.of (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) with hT
  set cInt := algebraicLineBundleFirstChernClass
    (masterCenterNormalData X I r hr codimension).1.over
    (masterCenterNormalData X I r hr codimension).2.2.1
    ((FiniteLocallyFreeSheaf.determinant (masterCenterNormalData X I r hr codimension).1.scheme r).obj
      (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1) with hcInt
  have hr2c : rationalToComplexCohomology Ttop 2
      ((integralCoefficientMap Ttop 2).hom ((cochainModelComparison ℤ Ttop 2).hom cInt))
      = complexIntegralClass Ttop 2 cInt := by
    rw [← cochainModelComparison_integralToRationalCohomology _ 2]
    exact rationalToComplexCohomology_cochainModelComparison_integralToRational _ _
  have hmap : DirectSum.map (rationalToComplexCohomology Ttop)
      (DirectSum.of _ 2 ((integralCoefficientMap Ttop 2).hom
        ((cochainModelComparison ℤ Ttop 2).hom cInt)))
      = DirectSum.of _ 2 (rationalToComplexCohomology Ttop 2
          ((integralCoefficientMap Ttop 2).hom ((cochainModelComparison ℤ Ttop 2).hom cInt))) :=
    DirectSum.map_of _ _ _
  rw [hmap, hr2c]
  have e : (DirectSum.of _ 2 (hScalar r j.val • complexIntegralClass Ttop 2 cInt) :
        OrdinaryCohomologyRing (ComplexPoint
          (masterCenterNormalData X I r hr codimension).1.over) ℂ)
      = hScalar r j.val • (DirectSum.of _ 2 (complexIntegralClass Ttop 2 cInt) :
        OrdinaryCohomologyRing (ComplexPoint
          (masterCenterNormalData X I r hr codimension).1.over) ℂ) :=
    DFinsupp.single_smul _ _
  rw [← e]
  exact rfl

/-- The second property of the branch-shift witness: for a represented curve class `d`
and `β` represented by it, the Kronecker pairing of the rational class `ρ` with the rational
image of `β` is the second coordinate of the center Novikov exponent. -/
theorem masterCenterBranchShift_kronecker_eq
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    [SmoothOfRelativeDimension (masterCenterNormalData X I r hr codimension).2.2.1
      (masterCenterNormalData X I r hr codimension).1.over.hom]
    [T2Space (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)]
    [SecondCountableTopology (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)]
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d : effectiveNumericalCurveClasses
      (masterCenterNormalData X I r hr codimension).1.structureMap)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over))
    (hβ : β ∈ representedStableMapHomologyClasses
      (masterCenterNormalData X I r hr codimension).1.over d) :
    ((TopCat.of (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)).singularKronecker
      (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2
      ((integralCoefficientMap (TopCat.of
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of
          (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)) 2).hom
          (algebraicLineBundleFirstChernClass
            (masterCenterNormalData X I r hr codimension).1.over
            (masterCenterNormalData X I r hr codimension).2.2.1
            ((FiniteLocallyFreeSheaf.determinant
              (masterCenterNormalData X I r hr codimension).1.scheme r).obj
              (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1))))).hom
      ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)) 2
        (HodgeAtoms.IntegralKronecker.homologyComparison
          (TopCat.of (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)) 2 β)) =
    (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℚ) := by
  classical
  set Ttop := TopCat.of (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) with hT
  set cInt := algebraicLineBundleFirstChernClass
    (masterCenterNormalData X I r hr codimension).1.over
    (masterCenterNormalData X I r hr codimension).2.2.1
    ((FiniteLocallyFreeSheaf.determinant (masterCenterNormalData X I r hr codimension).1.scheme r).obj
      (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1) with hcInt
  set ρ := (integralCoefficientMap Ttop 2).hom ((cochainModelComparison ℤ Ttop 2).hom cInt) with hρ
  letI : IsLocallyNoetherian (masterCenterNormalData X I r hr codimension).1.over.left :=
    inferInstanceAs (IsLocallyNoetherian (masterCenterNormalData X I r hr codimension).1.scheme)
  letI : LocallyOfFiniteType
      ((masterCenterNormalData X I r hr codimension).1.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (masterCenterNormalData X I r hr codimension).1.structureMap)
  letI : LocallyOfFiniteType (CategoryTheory.Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  rw [masterFourierNovikovExponents_center_snd]
  obtain ⟨n, F, hF⟩ := hβ
  have hcl :
      ((projectiveCycleClass (masterCenterNormalData X I r hr codimension).1.over 1).toAddMonoidHom.comp
        (((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom).comp
          ((cycleClass (X := (masterCenterNormalData X I r hr codimension).1.scheme) (k := 1)).comp
            (AddSubgroup.inclusion
              (show oneCycleGroup (masterCenterNormalData X I r hr codimension).1.scheme ≤
                  cyclesOfDimension (masterCenterNormalData X I r hr codimension).1.scheme 1 from
                fun _ hZ => mem_cyclesOfDimension_iff.mpr
                  (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩))))))
        (markedMapPointImageCycle
          (masterCenterNormalData X I r hr codimension).1.over.hom F.toStableMap.obj) =
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        Ttop 2
        (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numericalPairingStableMapCycleClass (masterCenterNormalData X I r hr codimension).1.over
      (masterCenterNormalData X I r hr codimension).2.2.1 F
  have hnd : mixedKroneckerPairing ℚ Ttop 2 ρ
      (((projectiveCycleClass (masterCenterNormalData X I r hr codimension).1.over 1).toAddMonoidHom.comp
        (((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom).comp
          ((cycleClass (X := (masterCenterNormalData X I r hr codimension).1.scheme) (k := 1)).comp
            (AddSubgroup.inclusion
              (show oneCycleGroup (masterCenterNormalData X I r hr codimension).1.scheme ≤
                  cyclesOfDimension (masterCenterNormalData X I r hr codimension).1.scheme 1 from
                fun _ hZ => mem_cyclesOfDimension_iff.mpr
                  (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩))))))
        (markedMapPointImageCycle
          (masterCenterNormalData X I r hr codimension).1.over.hom F.toStableMap.obj)) =
      ((oneCyclePairing (masterCenterNormalData X I r hr codimension).1.over.hom
        ((FiniteLocallyFreeSheaf.determinant
          (masterCenterNormalData X I r hr codimension).1.scheme r).obj
          (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1)
        (markedMapPointImageCycle
          (masterCenterNormalData X I r hr codimension).1.over.hom F.toStableMap.obj) : ℤ) : ℚ) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numericalPairingDegreeRational (masterCenterNormalData X I r hr codimension).1.over
      (masterCenterNormalData X I r hr codimension).2.2.1 _ _
  rw [hcl] at hnd
  have hkron := mixedKroneckerPairing_rat_apply Ttop 2 ρ
    ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 Ttop 2
      (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
  rw [← hkron, hnd]
  have h2 := degreeOnNumericalQuotient_mk
    (masterCenterNormalData X I r hr codimension).1.over.hom
    ((FiniteLocallyFreeSheaf.determinant
      (masterCenterNormalData X I r hr codimension).1.scheme r).obj
      (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1)
    (markedMapPointImageCycle
      (masterCenterNormalData X I r hr codimension).1.over.hom F.toStableMap.obj)
  have h3 : QuotientAddGroup.mk' (⨅ B : TauCeti.AlgebraicGeometry.InvertibleSheaf
      (masterCenterNormalData X I r hr codimension).1.scheme,
      (oneCyclePairing (masterCenterNormalData X I r hr codimension).1.over.hom B).ker)
      (markedMapPointImageCycle
        (masterCenterNormalData X I r hr codimension).1.over.hom F.toStableMap.obj)
      = d.val := hF
  rw [h3] at h2
  rw [← h2]

/-- The branch constants at the center are the multiples `hScalar r j` of one rational
divisor class, the first Chern class of the determinant of the normal bundle. Its pairing with
a represented curve class is the second coordinate of the center Novikov exponent. -/
theorem exists_masterCenterBranchShift_divisor
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Z := (masterCenterNormalData X I r hr codimension).1
    ∃ ρ : ↥((TopCat.of (ComplexPoint Z.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2),
      (∀ j : Fin (r - 1), masterCenterBranchShift X I r hr codimension j =
        hScalar r j.val • (DirectSum.map (rationalToComplexCohomology
          (TopCat.of (ComplexPoint Z.over))) (DirectSum.of _ 2 ρ) :
            OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)) ∧
      ∀ d, ∀ β ∈ representedStableMapHomologyClasses Z.over d,
        ((TopCat.of (ComplexPoint Z.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
          (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ).hom
            ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
              (TopCat.of (ComplexPoint Z.over)) 2
              (HodgeAtoms.IntegralKronecker.homologyComparison
                (TopCat.of (ComplexPoint Z.over)) 2 β)) =
          (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 : ℚ) := by
  classical
  letI : SmoothOfRelativeDimension (masterCenterNormalData X I r hr codimension).2.2.1
      (masterCenterNormalData X I r hr codimension).1.over.hom :=
    (masterCenterNormalData X I r hr codimension).2.2.2.1
  letI : T2Space (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) :=
    (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.1
  letI : SecondCountableTopology (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) :=
    (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.1
  dsimp only []
  refine ⟨(integralCoefficientMap (TopCat.of
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)) 2).hom
    ((cochainModelComparison ℤ (TopCat.of
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)) 2).hom
      (algebraicLineBundleFirstChernClass
        (masterCenterNormalData X I r hr codimension).1.over
        (masterCenterNormalData X I r hr codimension).2.2.1
        ((FiniteLocallyFreeSheaf.determinant
          (masterCenterNormalData X I r hr codimension).1.scheme r).obj
          (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1))), ?_, ?_⟩
  · intro j
    exact masterCenterBranchShift_eq_hScalar_smul X I r hr codimension j
  · intro d β hβ
    exact masterCenterBranchShift_kronecker_eq X I r hr codimension g d β hβ

end HodgeAtoms
