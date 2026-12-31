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

import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.pairing.api
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.homological_tangent.api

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

local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))

/-- The tangent class yields a common affine functional measuring section
degrees and the degrees of ordinary curves in the zero fibre. -/
theorem SeidelVariety.exists_affine_novikov_character {k : ℤ}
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
    ∃ (χ : EquivariantNumericalCurveGroup Y.over →+ ℂ) (c : ℂ),
      (∀ ε sec, E.IsSectionClass ε sec → (novikovCurveDegree E.variety ε : ℂ) = c + 2 * χ sec) ∧
      ∀ b : ↥(projectiveEffectiveCurveHomology Y.over),
        (homologicalNovikovDegree Y b : ℂ) = 2 * χ (ordinaryEquivariantCurveClass Y.over b) := by
  let _ := ComplexPoint.secondCountableTopology Y.over
  let _ := ComplexPoint.secondCountableTopology E.variety.over
  let X := TopCat.of (ComplexPoint E.variety.over)
  let Z := TopCat.of (ComplexPoint Y.over)
  let e := TopologicalSpace.dim E.variety.over.left
  let d := TopologicalSpace.dim Y.over.left
  have : SmoothOfRelativeDimension d (Y.over.left ↘ Sℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension d Y.over.hom)
  have : SmoothOfRelativeDimension e (E.variety.over.left ↘ Sℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension e E.variety.over.hom)
  let L := tangentDeterminant (R := ℂ) (X := E.variety.over.left) e
  let M := tangentDeterminant (R := ℂ) (X := Y.over.left) d
  let ξ := complexIntegralClass X 2 (algebraicLineBundleFirstChernClass E.variety.over e L)
  let P := P₁
  letI : SmoothOfRelativeDimension 1 P.hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective P.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace P.left := projective_line_connected
  obtain ⟨j, hj, ⟨iso⟩⟩ := E.fibreZero_pullback_tangentDeterminant action
  obtain ⟨χ,c,h,ho⟩ := E.affine_pairing action desc (TopCat.ofHom (Point.continuousMap j)) hj
    (Classical.choose (integral_complex_fundamental_class 1 P)) ξ
  refine ⟨χ,2*c,?_,?_⟩
  · rintro ε sec ⟨φ,hφ,b,hb,hp,hm,rfl⟩
    have he := h φ hφ _ hp hm
    refine (novikovCurveDegree_eq_twice_tangentPairing E.variety ε b (.inl hb)).trans ?_
    exact (congrArg (fun z : ℂ => 2 * z) he).trans (by ring)
  · intro b
    have he : (pb (TopCat.ofHom (Point.continuousMap j)) 2).hom ξ =
        complexIntegralClass Z 2 (algebraicLineBundleFirstChernClass Y.over d M) := by
      dsimp only [ξ]
      rw [complexIntegralClass_singularCohomologyMap,
        algebraicLineBundleFirstChernClass_pullback Y.over E.variety.over d e j L,
        algebraicLineBundleFirstChernClass_eq_of_iso Y.over d iso]
    have hb := ho b
    rw [he] at hb
    exact (homologicalNovikovDegree_eq_twice_tangentPairing Y b).trans
      (congrArg (fun z : ℂ => 2 * z) hb)

end HodgeAtoms
