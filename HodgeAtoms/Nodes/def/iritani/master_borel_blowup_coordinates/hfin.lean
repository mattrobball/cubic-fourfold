module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.smooth_center_uniform_codimension_dimensions
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import TauCeti.AlgebraicGeometry.Morphisms.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.stage_atlas

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The Borel groups of `W`, `X̃`, `X` and `Z` are finite-dimensional in every
degree. -/
theorem masterBorelFinrankFinite
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    ∀ k, FiniteDimensional ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k) ∧
        FiniteDimensional ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Xt) k) ∧
        FiniteDimensional ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k) ∧
        FiniteDimensional ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) k) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  dsimp only
  intro k
  obtain ⟨d, -, -, -, -, hsmoothX, hsmoothXt, -, hsmoothW, hXstage, hXtstage, -, hWstage⟩ :=
    masterBorelSupportCharts X I r hr hcodim g
  letI := hsmoothX
  letI := hsmoothXt
  letI := hsmoothW
  obtain ⟨n, r', -, -, -, hsmoothZ, -⟩ :=
    smoothCenter_uniformCodimension_dimensions X I r (fun z => by
      obtain ⟨m, hm1, hm2⟩ := hcodim z
      exact ⟨m, r, le_rfl, hm1, hm2⟩)
  haveI : SmoothOfRelativeDimension (n - r') (Z[X,I]).hom := hsmoothZ
  let inclZ : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
  have hinclZ : IsClosedImmersion inclZ.left :=
    show IsClosedImmersion I.subschemeι from inferInstance
  haveI : CompactSpace (ComplexPoint Z[X,I]) :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion inclZ).compactSpace
  haveI : T2Space (ComplexPoint Z[X,I]) :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion inclZ).t2Space
  have hZstage : BorelStageComplexManifolds (ComplexPoint Z[X,I]) (n - r') :=
    finiteBorelAtlasOfHolomorphicAction _ _ contMDiff_snd.contMDiffOn
  exact ⟨finiteDimensional_borelCohomology_of_stage hWstage k,
    finiteDimensional_borelCohomology_of_stage hXtstage k,
    finiteDimensional_borelCohomology_of_stage hXstage k,
    finiteDimensional_borelCohomology_of_stage hZstage k⟩

end HodgeAtoms
