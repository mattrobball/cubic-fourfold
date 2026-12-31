module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.component_curve_pairing
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantDegreeTwoCharacter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.numerical_curve_map_generators

public section

open AlgebraicGeometry CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- To identify the QDE character it suffices to check the proposed numerical
formula on fibre classes of maps from smooth projective curves. -/
theorem equivariantDegreeTwoCharacter_eq_of_fibre_curves
    (Y : SmoothProjectiveComplexVariety) [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2)
    (hξ : equivariantDivisorPairingKernel (ComplexPoint Y.over) (borelGeneratedCurveSubgroup Y.over) ≤
      (((TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation (ComplexPoint Y.over) 2) ℂ 2 ξ).hom.toAddMonoidHom).comp
          ((integralToComplexHomology (borelApproximation (ComplexPoint Y.over) 2) 2).comp
            (borelGeneratedCurveSubgroup Y.over).subtype)).ker)
    (χ : (oneCycleGroup Y.over.left ⧸
      (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.over.left,
        (oneCyclePairing Y.over.hom L).ker)) →+ ℂ)
    (hχ : ∀ (C : Over S) [ConnectedSpace C.left] [SmoothOfRelativeDimension 1 C.hom]
      [IsProjective C.hom] [AlgebraicGeometry.IsNoetherian C.left] (f : C ⟶ Y.over),
      χ (numericalCurveClassOfMap Y.over.hom f.left) =
        masterNumericalCharacter Y.over ξ hξ (masterFibreCurveClass Y.over C f))
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    equivariantDegreeTwoCharacter Y ξ d = χ d.val := by
  let : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  let : LocallyOfFiniteType (Y.over.left ↘ S) := inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  let : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
  let : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
  let inc := borelFibreInclusion (ComplexPoint Y.over) 2
  let x := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) inc 2).hom ξ
  let p := (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose x
  rw [equivariantDegreeTwoCharacter_apply]
  change d.val ∈ p.eqLocus χ
  suffices h : p.eqLocus χ = ⊤ by rw [h]; exact AddSubgroup.mem_top _
  apply numericalCurveMapGenerators Y.over
  intro C _ _ _ _ f
  change p (numericalCurveClassOfMap Y.structureMap f.left) = _
  rw [hχ C f]
  let c := Classical.choose (integral_complex_fundamental_class 1 C)
  let u := TopCat.ofHom (Point.continuousMap f)
  let v := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).map u).hom c
  let β := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).map (u ≫ inc)).hom c
  have hβ : β ∈ borelGeneratedCurveSubgroup Y.over := by
    apply AddSubgroup.subset_closure
    exact Or.inl ⟨C, inferInstance, inferInstance, inferInstance, f, rfl⟩
  have he : masterFibreCurveClass Y.over C f = QuotientAddGroup.mk ⟨β, hβ⟩ := rfl
  rw [he, masterNumericalCharacter_mk]
  refine (masterNumPair_curve Y C f c
    (Classical.choose_spec (integral_complex_fundamental_class 1 C)).1 x).trans ?_
  have hm : β = (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map inc).hom v := by
    unfold β v
    rw [Functor.map_comp]
    rfl
  change _ = (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
    (borelApproximation (ComplexPoint Y.over) 2) ℂ 2 ξ).hom
      (integralToComplexHomology (borelApproximation (ComplexPoint Y.over) 2) 2 β)
  rw [hm]
  exact singularKronecker_integralToComplexHomology_naturality inc ξ v

end HodgeAtoms
