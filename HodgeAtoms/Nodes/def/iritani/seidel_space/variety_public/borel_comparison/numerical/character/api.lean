module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.numerical.tangent.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_fibre_zero.tangent.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.pullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open scoped AlgebraicGeometry MonObj
namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "C₂" => ModuleCat.of ℂ ℂ
local notation "pb" => TopCat.singularCohomologyMap (R := C₂) (k := ℂ) (M := C₂)

/-- The tangent class yields a common additive functional measuring section
degrees and the degrees of ordinary curves in the zero fibre. -/
theorem SeidelVariety.exists_novikov_character {k : ℤ} (hk : k = 1 ∨ k = -1)
    {Y : SmoothProjectiveComplexVariety} [ModObj (T₁).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (action : IsRankOneTorusAction Y)
    (desc : let B := borelApproximation (ComplexPoint Y.over) 2
            let H := borelGeneratedCurveSubgroup Y.over
            let K := equivariantDivisorPairingKernel (ComplexPoint Y.over) H
            ∀ ξB : B.singularCohomology C₂ ℂ C₂ 2,
              ∃ χ : EquivariantNumericalCurveGroup Y.over →+ ℂ, ∀ b : H,
                χ (QuotientAddGroup.mk' K b) =
                  (B.singularKronecker (R := C₂) (M := C₂) ℂ 2 ξB).hom
                    (integralToComplexHomology B 2 b.val)) :
    ∃ χ : EquivariantNumericalCurveGroup Y.over →+ ℂ,
      (∀ ε sec, E.IsSectionClass ε sec → (novikovCurveDegree E.variety ε : ℂ) = 2 * χ sec) ∧
      ∀ (q : effectiveNumericalCurveClasses Y.structureMap)
        (b : ↥(projectiveEffectiveCurveHomology Y.over)),
        integralToNumericalCurveClass Y.over b = q.val →
          (novikovCurveDegree Y q : ℂ) = 2 * χ (ordinaryEquivariantCurveClass Y.over b) := by
  let _ := ComplexPoint.secondCountableTopology Y.over
  let _ := ComplexPoint.secondCountableTopology E.variety.over
  let X := TopCat.of (ComplexPoint E.variety.over)
  let Z := TopCat.of (ComplexPoint Y.over)
  let B := borelApproximation (ComplexPoint Y.over) 2
  let e := TopologicalSpace.dim E.variety.over.left
  let d := TopologicalSpace.dim Y.over.left
  have : SmoothOfRelativeDimension d (Y.over.left ↘ Sℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension d Y.over.hom)
  have : SmoothOfRelativeDimension e (E.variety.over.left ↘ Sℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension e E.variety.over.hom)
  let L := tangentDeterminant (R := ℂ) (X := E.variety.over.left) e
  let M := tangentDeterminant (R := ℂ) (X := Y.over.left) d
  let ξ := complexIntegralClass X 2 (algebraicLineBundleFirstChernClass E.variety.over e L)
  obtain ⟨ξB, hξB, hf⟩ := E.exists_borel_two_lift hk ξ
  obtain ⟨χ, hχ⟩ := desc ξB
  have hχ' (b : borelGeneratedCurveSubgroup Y.over) :
      χ (QuotientAddGroup.mk b) =
        (B.singularKronecker (R := C₂) (M := C₂) ℂ 2 ξB).hom
          (integralToComplexHomology B 2 b.val) := hχ b
  have nat (A : TopCat.{0}) (f : A ⟶ B) (b : Singular.Homology ℤ A 2) :
      (A.singularKronecker (R := C₂) (M := C₂) ℂ 2 ((pb f 2).hom ξB)).hom
        (integralToComplexHomology A 2 b) =
      (B.singularKronecker (R := C₂) (M := C₂) ℂ 2 ξB).hom
        (integralToComplexHomology B 2
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map f).hom b)) :=
    singularKronecker_integralToComplexHomology_naturality f ξB b
  refine ⟨χ, ?_, ?_⟩
  · rintro ε sec ⟨φ, hφ, c, hc, _, hm, rfl⟩
    have h := nat X (E.toBorel φ hφ) (IntegralKronecker.homologyComparison X 2 c)
    rw [hξB φ hφ] at h
    rw [hχ']
    exact (novikovCurveDegree_eq_twice_tangentPairing E.variety ε c (.inl hc)).trans
      (congrArg (fun z : ℂ => 2 * z) h)
  · intro q b hb
    obtain ⟨j, hj, ⟨iso⟩⟩ := E.fibreZero_pullback_tangentDeterminant action
    let f := borelFibreInclusion (ComplexPoint Y.over) 2
    have he : (pb f 2).hom ξB =
        complexIntegralClass Z 2 (algebraicLineBundleFirstChernClass Y.over d M) := by
      rw [hf (TopCat.ofHom (Point.continuousMap j)) hj]
      dsimp only [ξ]
      rw [complexIntegralClass_singularCohomologyMap,
        algebraicLineBundleFirstChernClass_pullback Y.over E.variety.over d e j L,
        algebraicLineBundleFirstChernClass_eq_of_iso Y.over d iso]
    have h := nat Z f (IntegralKronecker.homologyComparison Z 2 b.val)
    rw [he] at h
    dsimp only [ordinaryEquivariantCurveClass, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hχ']
    exact (novikovCurveDegree_eq_twice_tangentPairing Y q b.val
      (.inr ⟨b, rfl, hb⟩)).trans (congrArg (fun z : ℂ => 2 * z) h)

end HodgeAtoms
