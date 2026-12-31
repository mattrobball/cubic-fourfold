module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Topology.UnitInterval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.fixed_center_degree_two_specialization.center_path_connected
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I
set_option quotPrecheck false in
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
set_option quotPrecheck false in
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- Every point of the infinity component has the path-fixed property: any two
complex points of `X`, mapped into the master blowup by `g.infinityComponent`,
are joined by a path in `W(ℂ)` all of whose points are fixed by the lifted
scaling action. -/
@[blueprint "master_infinity_fixed_paths"]
theorem masterInfinityFixedPaths
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X Ttor) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ x y : ComplexPoint X,
      ∃ gam : C(unitInterval, ComplexPoint W[X,I]),
        gam 0 = Point.continuousMap g.infinityComponent x ∧
        gam 1 = Point.continuousMap g.infinityComponent y ∧
        ∀ (s : unitInterval) (t : ℂˣ), t • gam s = gam s := by
  letI : ModObj (Grp.X Ttor) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  intro x y
  haveI : ConnectedSpace X.left := inferInstance
  haveI : PathConnectedSpace (ComplexPoint X) :=
    smoothConnectedProjectiveComplexPointsPathConnected X
  obtain ⟨gamX⟩ := PathConnectedSpace.joined x y
  have hfix := masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
    (iF := g.infinityComponent) (by simp)
  refine ⟨(Point.continuousMap g.infinityComponent).comp gamX.toContinuousMap, ?_, ?_, ?_⟩
  · exact congrArg (⇑(Point.continuousMap g.infinityComponent)) gamX.source
  · exact congrArg (⇑(Point.continuousMap g.infinityComponent)) gamX.target
  · intro s t
    exact (hfix t (gamX.toContinuousMap s)).symm

end HodgeAtoms
