module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import all HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api.«module»
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.injective
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api.«module».api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
import all HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I

section

variable (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  (ω : AmpleRealDivisorClass C[X,I].blowUp)

/-- Identify the localized rational Givental ring with its total-degree Novikov completion.
The inverse assembles an element from its family of homogeneous pieces. -/
def localizedRationalGiventalCompletionEquiv :=
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let lattice := equivariantCurveLattice ℂ X I r hr hcodim _ g
  let energy := masterEffectiveEnergy X I r hr hcodim g
    (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g)
    ω
  let grading := localizedBorelLoopDegree (ComplexPoint W[X,I]) ℂ
  let curveDegree := lattice.1.2.2.2.comp lattice.2.1.1.subtype
  let completion := totalDegreeNovikovCompletion energy grading curveDegree
  let equiv := RingEquiv.refl completion
  show localizedRationalGiventalSpace X I r hr hcodim g ω ≃+* completion from by
    delta localizedRationalGiventalSpace
    with_reducible exact equiv

/-- Complex scalars act on each total-degree piece of the rational Givental space. -/
@[no_expose] instance localizedRationalGiventalSpaceModule :
    Module ℂ (localizedRationalGiventalSpace X I r hr hcodim g ω) := by
  delta localizedRationalGiventalSpace
  exact totalDegreeNovikovCompletionModule _ _ _

/-- Both descriptions of summation give the same set of energy-finite series. -/
theorem localizedRationalGiventalToSeries_range :
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let lattice := equivariantCurveLattice ℂ X I r hr hcodim _ g
  let energy := masterEffectiveEnergy X I r hr hcodim g
    (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g)
    ω
  let grading := localizedBorelLoopDegree (ComplexPoint W[X,I]) ℂ
  let curveDegree := lattice.1.2.2.2.comp lattice.2.1.1.subtype
  Set.range (localizedRationalGiventalToSeries X I r hr hcodim g ω) =
    Set.range (totalDegreeNovikovToSeries energy grading curveDegree) := by
  rfl

/-- The Givental series of the element assembled from a total-degree completion
element is the total-degree Novikov series of that element. -/
theorem localizedRationalGiventalToSeries_completionEquiv_symm :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    ∀ (x : totalDegreeNovikovCompletion
      (masterEffectiveEnergy X I r hr hcodim g
        (masterOrdinaryCurveCoord_surjective X I r hr hcodim _ g) ω)
      (localizedBorelLoopDegree (ComplexPoint W[X,I]) ℂ)
      ((equivariantCurveLattice ℂ X I r hr hcodim _ g).1.2.2.2.comp
        (equivariantCurveLattice ℂ X I r hr hcodim _ g).2.1.1.subtype)),
    localizedRationalGiventalToSeries X I r hr hcodim g ω
        ((localizedRationalGiventalCompletionEquiv X I r hr hcodim g ω).symm x) =
      totalDegreeNovikovToSeries _ _ _ x := by
  intro _
  rfl


/-- The Givental series map on the localized rational Givental space is
injective: an element is determined by its total-degree Novikov series. -/
theorem localizedRationalGiventalToSeries_injective :
    Function.Injective (localizedRationalGiventalToSeries X I r hr hcodim g ω) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  have hfun : localizedRationalGiventalToSeries X I r hr hcodim g ω =
      (totalDegreeNovikovToSeries _ _ _) ∘
        (localizedRationalGiventalCompletionEquiv X I r hr hcodim g ω) := by
    funext x
    show localizedRationalGiventalToSeries X I r hr hcodim g ω x =
      totalDegreeNovikovToSeries _ _ _
        (localizedRationalGiventalCompletionEquiv X I r hr hcodim g ω x)
    rw [← localizedRationalGiventalToSeries_completionEquiv_symm,
      RingEquiv.symm_apply_apply]
  rw [hfun]
  exact Function.Injective.comp
    (totalDegreeNovikovToSeries_injective (localizedBorelLoopDegree_isInternal _ _))
    (EquivLike.injective _)

/-- Summation of the homogeneous pieces preserves complex scalar multiplication. -/
theorem localizedRationalGiventalToSeries_smul (α : ℂ)
    (x : localizedRationalGiventalSpace X I r hr hcodim g ω) :
    localizedRationalGiventalToSeries X I r hr hcodim g ω (α • x) =
      α • localizedRationalGiventalToSeries X I r hr hcodim g ω x := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  exact totalDegreeNovikovToSeries_smul _ _ _ α x

end

end HodgeAtoms
