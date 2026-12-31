module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.twisted
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.stage_kernel
import HodgeAtoms.Nodes.«def».iritani.borel_stage_euler
import HodgeAtoms.Nodes.«def».iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates

public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms
local notation "C₂" => ModuleCat.of ℂ ℂ
local notation "pb" => TopCat.singularCohomologyMap (R := C₂) (k := ℂ) (M := C₂)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))

/-- A degree-two class vanishing on the zero fibre comes from the projective line. -/
theorem SeidelVariety.kernel_two {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (j : TopCat.of (ComplexPoint Y.over) ⟶ TopCat.of (ComplexPoint E.variety.over))
    (hj : ∀ y, j y = E.points (seidelFibreZero k (ComplexPoint Y.over) y))
    (ξ : (TopCat.of (ComplexPoint E.variety.over)).singularCohomology C₂ ℂ C₂ 2)
    (hξ : (pb j 2).hom ξ = 0) :
    let π : C(ComplexPoint E.variety.over, ComplexPoint P₁) :=
      (⟨ComplexProjectiveSpace.projectivizationToComplexPoint (n := 1),
        ComplexProjectiveSpace.continuous_projectivizationToComplexPoint⟩ :
        C(_, ComplexPoint P₁)).comp
          ((seidelProjection k (ComplexPoint Y.over)).comp E.points.symm.toContinuousMap)
    ∃ η : (TopCat.of (ComplexPoint P₁)).singularCohomology C₂ ℂ C₂ 2,
      (pb (TopCat.ofHom π) 2).hom η = ξ := by
  intro π
  let F := ComplexPoint Y.over
  let X := ComplexPoint E.variety.over
  have : ConnectedSpace F := complexPoint_connectedSpace Y.over
  have : PathConnectedSpace X :=
    (ComplexPoint.pathConnectedSpace_iff_connectedSpace E.variety.over).mpr
      (complexPoint_connectedSpace E.variety.over)
  obtain ⟨hc,e,b,he,hb⟩ := seidelSpace_twisted_borel_one k F
  obtain ⟨g,hg⟩ := projectiveLineCoordinateHomeomorph 1
  let pts := E.points
  let a := pts.symm.trans e
  letI := cocharacterTwistAction k F
  let B := borelApproximation F 1
  have : PathConnectedSpace B := a.pathConnectedSpace
  let i : TopCat.of X ≅ B := TopCat.isoOfHomeo a
  have hi : borelFibreInclusion F 1 ≫ i.inv = j := by
    apply TopCat.ext
    intro y
    rw [TopCat.comp_app, hj]
    change a.symm _ = _
    apply a.symm_apply_eq.mpr
    change _ = e (pts.symm (pts _))
    rw [Homeomorph.symm_apply_apply, he]
  have hzero : borelStageRes F 1 2 ((pb i.inv 2).hom ξ) = 0 := by
    rw [borelStageRes_apply]
    change (pb i.inv 2 ≫ pb (borelFibreInclusion F 1) 2).hom ξ = 0
    rw [← TopCat.singularCohomologyMap_comp,hi,hξ]
  obtain ⟨c,hu⟩ := borelStageRes_two_kernel F _ hzero
  let l := TopCat.ofHom (b.comp g.symm.toContinuousMap)
  have hπ : i.hom ≫ TopCat.ofHom (finiteModelProjectiveProjection F 1) =
      TopCat.ofHom π ≫ l := by
    apply TopCat.ext
    intro x
    change finiteModelProjectiveProjection F 1 (e (pts.symm x)) = b (g.symm (π x))
    rw [hb]
    apply congrArg b
    symm
    apply g.symm_apply_eq.mpr
    exact (hg _).symm
  refine ⟨c • (pb l 2).hom (weightOneChernClass 1), ?_⟩
  have h := congrArg (fun u => (pb i.hom 2).hom u) hu
  change (pb i.inv 2 ≫ pb i.hom 2).hom ξ = _ at h
  rw [← TopCat.singularCohomologyMap_comp, i.hom_inv_id, TopCat.singularCohomologyMap_id,
    map_smul] at h
  rw [map_smul]
  change ξ = c • (pb (TopCat.ofHom (finiteModelProjectiveProjection F 1)) 2 ≫ pb i.hom 2).hom
    (weightOneChernClass 1) at h
  rw [← show (pb l 2 ≫ pb (TopCat.ofHom π) 2) =
      pb (TopCat.ofHom (finiteModelProjectiveProjection F 1)) 2 ≫ pb i.hom 2 by
      rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp]
      exact congrArg (fun f => pb f 2) hπ.symm] at h
  exact h.symm

end HodgeAtoms
