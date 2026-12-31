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

import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.affine_lift.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.section_pairings
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.borel_independent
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
local notation "V" => (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)

/-- Pairing with any two-class on the Seidel variety is affine in the
equivariant numerical class for cycles of prescribed base degree. The linear
part restricts to evaluation on the ordinary fibre. -/
theorem SeidelVariety.affine_pairing {k : ℤ}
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
                    (integralToComplexHomology B 2 b.val))
    (j : TopCat.of (ComplexPoint Y.over) ⟶ TopCat.of (ComplexPoint E.variety.over))
    (hj : ∀ y, j y = E.points (seidelFibreZero k (ComplexPoint Y.over) y))
    (z : Singular.Homology ℤ (TopCat.of (ComplexPoint P₁)) 2)
    (ξ : (TopCat.of (ComplexPoint E.variety.over)).singularCohomology C₂ ℂ C₂ 2) :
    let π : C(ComplexPoint E.variety.over, ComplexPoint P₁) :=
      (⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
        C(_, ComplexPoint P₁)).comp
          ((seidelProjection k (ComplexPoint Y.over)).comp E.points.symm.toContinuousMap)
    let X := TopCat.of (ComplexPoint E.variety.over)
    let Z := TopCat.of (ComplexPoint Y.over)
    ∃ (χ : EquivariantNumericalCurveGroup Y.over →+ ℂ) (c : ℂ),
      (∀ (φ : C(SeidelVector, V)) (hφ : ∀ (s : ℂˣ) (v : SeidelVector),
          (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
          (b : Singular.Homology ℤ X 2),
          Singular.homologyMap ℤ 2 (TopCat.ofHom π) b = z →
          ∀ hm : Singular.homologyMap ℤ 2 (E.toBorel φ hφ) b ∈ borelGeneratedCurveSubgroup Y.over,
            (X.singularKronecker (R := C₂) (M := C₂) ℂ 2 ξ).hom (integralToComplexHomology X 2 b) =
              χ (QuotientAddGroup.mk ⟨_,hm⟩) + c) ∧
      ∀ b : ↥(projectiveEffectiveCurveHomology Y.over),
        (Z.singularKronecker (R := C₂) (M := C₂) ℂ 2 ((pb j 2).hom ξ)).hom
          (integralToComplexHomology Z 2 (IntegralKronecker.homologyComparison Z 2 b.val)) =
            χ (ordinaryEquivariantCurveClass Y.over b) := by
  intro π X Z
  let B := borelApproximation (ComplexPoint Y.over) 2
  let P := TopCat.of (ComplexPoint P₁)
  obtain ⟨ξB,hres,hbase⟩ := E.exists_borel_two_affine action j hj ξ
  obtain ⟨χ, hχ⟩ := desc ξB
  have hχ' (b : borelGeneratedCurveSubgroup Y.over) :
      χ (QuotientAddGroup.mk b) =
        (B.singularKronecker (R := C₂) (M := C₂) ℂ 2 ξB).hom
          (integralToComplexHomology B 2 b.val) := hχ b
  have hord (b : ↥(projectiveEffectiveCurveHomology Y.over)) :
      (Z.singularKronecker (R := C₂) (M := C₂) ℂ 2 ((pb j 2).hom ξ)).hom
        (integralToComplexHomology Z 2 (IntegralKronecker.homologyComparison Z 2 b.val)) =
          χ (ordinaryEquivariantCurveClass Y.over b) := by
    rw [← hres]
    dsimp only [ordinaryEquivariantCurveClass, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hχ']
    exact singularKronecker_integralToComplexHomology_naturality
      (borelFibreInclusion (ComplexPoint Y.over) 2) ξB _
  by_cases hex : ∃ ψ : C(SeidelVector, V), ∀ (s : ℂˣ) (v : SeidelVector),
      (ψ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (ψ v).val
  · obtain ⟨ψ,hψ⟩ := hex
    obtain ⟨θ,hθ⟩ := hbase ψ hψ
    refine ⟨χ,(P.singularKronecker (R := C₂) (M := C₂) ℂ 2 θ).hom
      (integralToComplexHomology P 2 z),?_,hord⟩
    intro φ hφ b hz hm
    have he : ξ = (pb (E.toBorel φ hφ) 2).hom ξB + (pb (TopCat.ofHom π) 2).hom θ := by
      rw [E.toBorel_two_independent φ ψ hφ hψ]
      exact hθ
    rw [he, map_add, ModuleCat.hom_add, LinearMap.add_apply,hχ']
    refine congrArg₂ (· + ·) ?_ ?_
    · exact singularKronecker_integralToComplexHomology_naturality (E.toBorel φ hφ) ξB b
    · rw [← hz]
      exact singularKronecker_integralToComplexHomology_naturality (TopCat.ofHom π) θ b
  exact ⟨χ,0,fun φ hφ => (hex ⟨φ,hφ⟩).elim,hord⟩

/-- All numerical sections above the same equivariant class coincide. -/
theorem SeidelVariety.section_subsingleton {k : ℤ}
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
                    (integralToComplexHomology B 2 b.val))
    (sec : EquivariantNumericalCurveGroup Y.over) :
    Set.Subsingleton {ε : effectiveNumericalCurveClasses E.variety.structureMap |
      E.IsSectionClass ε sec} := by
  intro ε hε ε' hε'
  obtain ⟨φ,hφ,b,hb,hp,hm,hq⟩ := hε
  obtain ⟨ψ,hψ,b',hb',hp',hm',hq'⟩ := hε'
  refine seidelSection_numerical_of_pairings E.variety ε ε' b b' hb hb' ?_
  intro X ξ
  let j := TopCat.ofHom (E.points.toContinuousMap.comp (seidelFibreZero k (ComplexPoint Y.over)))
  let P := P₁
  letI : SmoothOfRelativeDimension 1 P.hom := projective_space_smooth_relative_dimension 1
  letI : IsProjective P.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace P.left := projective_line_connected
  obtain ⟨χ,c,h,_⟩ := E.affine_pairing action desc j (fun _ => rfl)
    (Classical.choose (integral_complex_fundamental_class 1 P)) ξ
  have h1 := h φ hφ _ hp hm
  have h2 := h ψ hψ _ hp' hm'
  rw [hq] at h1
  rw [hq'] at h2
  exact h1.trans h2.symm

end HodgeAtoms
