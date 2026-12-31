module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import Mathlib.Topology.CWComplex.Classical.Basic
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_analytic_point_homeomorph.projective_space_complex_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.serre_h2_kernel_of_simply_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.borel_fibre_inclusion_homeomorph

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)

/-- Low-degree Serre step for the stage-2 Borel fibration of the standard
projective line: assuming the stage-2 Borel projection is a Serre fibration,
the base second finite Borel model of a point has a CW structure on its whole
underlying set, is Hausdorff, and has vanishing integral singular homology in
degrees 1 and 3, the complex points of the projective line are path-connected
with vanishing degree-1 integral singular homology, a degree-2 class of the
second finite Borel model whose Borel projection is zero comes from the fibre
along the fibre inclusion. -/
@[blueprint "borel_stage2_serre_h2_kernel_eq_fibre_image"]
theorem borelStage2SerreH2KernelEqFibreImage :
    letI : ModObj (Grp.X Ttor) Pline :=
      projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    TauCeti.TopCat.serreFibrations
        (borelApproximationMap (ContinuousMap.const (ComplexPoint Pline) PUnit.unit)
          (fun _ _ => Subsingleton.elim _ _) 2) →
      Nonempty (Topology.CWComplex (Set.univ : Set ↑(borelApproximation PUnit.{1} 2))) →
      T2Space ↑(borelApproximation PUnit.{1} 2) →
      Subsingleton ↑(AlgebraicTopology.Singular.Homology ℤ
        (borelApproximation PUnit.{1} 2) 1) →
      Subsingleton ↑(AlgebraicTopology.Singular.Homology ℤ
        (borelApproximation PUnit.{1} 2) 3) →
      PathConnectedSpace (ComplexPoint Pline) →
      Subsingleton ↑(AlgebraicTopology.Singular.Homology ℤ
        (TopCat.of (ComplexPoint Pline)) 1) →
    ∀ (z : ↑(AlgebraicTopology.Singular.Homology ℤ
        (borelApproximation (ComplexPoint Pline) 2) 2)),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map
          (borelApproximationMap (ContinuousMap.const (ComplexPoint Pline) PUnit.unit)
            (fun _ _ => Subsingleton.elim _ _) 2)).hom z = 0 →
      ∃ w : ↑(AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint Pline)) 2),
        z = (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ ℤ)).map
              (borelFibreInclusion (ComplexPoint Pline) 2)).hom w := by
  let : ModObj (Grp.X Ttor) Pline :=
    projectiveLineChartAction (k := ℂ) (index := Fin 1)
  let : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  let : MulAction ℂˣ (ComplexPoint Pline) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  intro hp _ _ _ _ _ _ z hz
  have : ContinuousSMul ℂˣ (ComplexPoint Pline) := complexPoint_continuousSMul Pline
  let p := borelApproximationMap (ContinuousMap.const (ComplexPoint Pline) PUnit.unit)
    (fun _ _ => Subsingleton.elim _ _) 2
  let eb : ↑(borelApproximation PUnit.{1} 2) ≃ₜ TauCeti.ComplexProjectiveSpace 2 :=
    (finiteModelProjectiveProjection_point_isHomeomorph (n := 2)).homeomorph
  have : SimplyConnectedSpace ↑(borelApproximation PUnit.{1} 2) :=
    eb.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  obtain ⟨ey⟩ := projectiveSpaceComplexPointsHomeomorph 1
  have : SimplyConnectedSpace (ComplexPoint Pline) :=
    ey.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  obtain ⟨b, e, he⟩ := borelFibreInclusionHomeomorph (ComplexPoint Pline) 2
  have : SimplyConnectedSpace (p.fiber b) :=
    e.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance
  obtain ⟨w, hw⟩ := serreH2KernelOfSimplyConnected hp b z hz
  let g : p.fiber b ⟶ TopCat.of (ComplexPoint Pline) := TopCat.ofHom e.symm.toContinuousMap
  have hg : g ≫ borelFibreInclusion (ComplexPoint Pline) 2 = p.fiberι b := by
    apply TopCat.ext
    intro x
    rw [TopCat.Hom.fiberι_apply]
    exact (he (e.symm x)).symm.trans (congrArg Subtype.val (e.apply_symm_apply x))
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  refine ⟨(H.map g).hom w, ?_⟩
  exact hw.trans (congrArg (fun f => (H.map f).hom w) hg.symm |>.trans (by
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]))

end HodgeAtoms
