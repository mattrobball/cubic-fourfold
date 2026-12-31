module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.base_kernel
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.fibre.api
import HodgeAtoms.Nodes.«def».iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.«def».iritani.borel_stage_res_surjective
import HodgeAtoms.Nodes.«def».iritani.borel_lefschetz_class
import HodgeAtoms.Nodes.«def».iritani.borel_lefschetz_exists
import HodgeAtoms.Nodes.«def».iritani.ordinary_vanish_above_dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped MonObj
namespace HodgeAtoms
local notation "C₂" => ModuleCat.of ℂ ℂ
local notation "pb" => TopCat.singularCohomologyMap (R := C₂) (k := ℂ) (M := C₂)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "V" => (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)

/-- A degree-two class on a Seidel variety splits into a fibre-compatible
Borel lift and a base class, even for the zero cocharacter. -/
theorem SeidelVariety.exists_borel_two_affine {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (action : IsRankOneTorusAction Y)
    (j : TopCat.of (ComplexPoint Y.over) ⟶ TopCat.of (ComplexPoint E.variety.over))
    (hj : ∀ y, j y = E.points (seidelFibreZero k (ComplexPoint Y.over) y))
    (ξ : (TopCat.of (ComplexPoint E.variety.over)).singularCohomology C₂ ℂ C₂ 2) :
    let π : C(ComplexPoint E.variety.over, ComplexPoint P₁) :=
      (⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
        C(_, ComplexPoint P₁)).comp
          ((seidelProjection k (ComplexPoint Y.over)).comp E.points.symm.toContinuousMap)
    ∃ ξB : (borelApproximation (ComplexPoint Y.over) 2).singularCohomology C₂ ℂ C₂ 2,
      (pb (borelFibreInclusion (ComplexPoint Y.over) 2) 2).hom ξB = (pb j 2).hom ξ ∧
      ∀ (φ : C(SeidelVector, V)) (hφ : ∀ (s : ℂˣ) (v : SeidelVector),
          (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val),
        ∃ θ : (TopCat.of (ComplexPoint P₁)).singularCohomology C₂ ℂ C₂ 2,
          ξ = (pb (E.toBorel φ hφ) 2).hom ξB + (pb (TopCat.ofHom π) 2).hom θ := by
  intro π
  let n := TopologicalSpace.dim Y.over.left
  have : SmoothOfRelativeDimension n Y.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral Y.over.hom
  obtain ⟨a, h⟩ := exists_borel_lefschetz_class Y action n
  have hinj := borelLambda_injective_of_lefschetz_class (ComplexPoint Y.over) a n
    (ordinaryCohomologyRing_vanish_above_dimension Y n) h
  obtain ⟨ξB,hξB⟩ := borelStageRes_surjective_of_lambda_injective (ComplexPoint Y.over)
    hinj 2 ((pb j 2).hom ξ)
  rw [borelStageRes_apply] at hξB
  refine ⟨ξB,hξB,?_⟩
  intro φ hφ
  have hz : (pb j 2).hom (ξ - (pb (E.toBorel φ hφ) 2).hom ξB) = 0 := by
    rw [map_sub, sub_eq_zero]
    change _ = (pb (E.toBorel φ hφ) 2 ≫ pb j 2).hom ξB
    rw [← TopCat.singularCohomologyMap_comp, E.toBorel_fibre_pullback φ hφ j hj, hξB]
  obtain ⟨θ,hθ⟩ := E.kernel_two j hj _ hz
  exact ⟨θ,sub_eq_iff_eq_add'.mp hθ.symm⟩

end HodgeAtoms
