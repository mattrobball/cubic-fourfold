module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.borel_stage2_projection_serre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.borel_stage2_base_cw_homology_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.borel_stage2_fibre_path_connected_h1_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.borel_stage2_serre_h2_kernel_eq_fibre_image

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)

/-- Kernel/image step for the stage-2 Borel fibration of the standard projective
line in integral singular homology: a degree-2 class of the Borel model of
`Pline(ℂ)` whose projection to the Borel model of a point is zero comes from
the fibre along the fibre inclusion. Left open as a named decomposition step
(see the node sketch). -/
@[blueprint "borel_h2_kernel_eq_fibre_image"]
theorem borelH2KernelEqFibreImage :
    letI : ModObj (Grp.X Ttor) Pline :=
      projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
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
  intro z hz
  exact borelStage2SerreH2KernelEqFibreImage
    borelStage2ProjectionMemSerreFibrations
    borelStage2BaseCWAndHomologyVanishing.1
    borelStage2BaseCWAndHomologyVanishing.2.1
    borelStage2BaseCWAndHomologyVanishing.2.2.1
    borelStage2BaseCWAndHomologyVanishing.2.2.2
    borelStage2FibrePathConnectedH1Zero.1
    borelStage2FibrePathConnectedH1Zero.2
    z hz

end HodgeAtoms
