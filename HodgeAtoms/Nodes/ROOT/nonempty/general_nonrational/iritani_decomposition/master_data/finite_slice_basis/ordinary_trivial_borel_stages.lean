module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.borelUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.stage_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)

/-- The ordinary exceptional divisor and the ordinary blowup, with a trivial action of the
nonzero complex scalars, have finite Borel stages that are compact complex manifolds, with
the normalized homogeneous-coordinate charts as local biholomorphisms. -/
@[blueprint "ordinary_trivial_borel_stages"]
theorem ordinaryTrivialBorelStages
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    [MulAction ℂˣ (ComplexPoint D[X,I])] [ContinuousSMul ℂˣ (ComplexPoint D[X,I])]
    (htrivD : ∀ (t : ℂˣ) (y : ComplexPoint D[X,I]), t • y = y)
    [MulAction ℂˣ (ComplexPoint Bl[X,I])] [ContinuousSMul ℂˣ (ComplexPoint Bl[X,I])]
    (htrivB : ∀ (t : ℂˣ) (y : ComplexPoint Bl[X,I]), t • y = y) :
    letI := h.ordinaryDivisorHausdorff
    letI := h.ordinaryAmbientHausdorff
    letI := h.ordinaryDivisorSecondCountable
    letI := h.ordinaryAmbientSecondCountable
    letI := h.ordinaryDivisorSmooth
    letI := h.ordinaryAmbientSmooth
    BorelStageComplexManifolds (ComplexPoint D[X,I]) h.ordinaryDivisorDimension ∧
      BorelStageComplexManifolds (ComplexPoint Bl[X,I]) h.ordinaryAmbientDimension := by
  let := h.ordinaryDivisorHausdorff
  let := h.ordinaryAmbientHausdorff
  let := h.ordinaryDivisorSecondCountable
  let := h.ordinaryAmbientSecondCountable
  let := h.ordinaryDivisorSmooth
  let := h.ordinaryAmbientSmooth
  let : IsProjective X.hom := hX.2
  let : IsProjective (Bl[X,I]).hom :=
    (blowup_projectivity I).2
  let : CompactSpace (ComplexPoint Bl[X,I]) :=
    IsProjective.complexPoint_compactSpace (X := Bl[X,I])
  let j : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
  let : IsClosedImmersion j.left := by
    change IsClosedImmersion I.exceptionalDivisor.subschemeι
    infer_instance
  let : CompactSpace (ComplexPoint D[X,I]) :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion j).compactSpace
  have hholD : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ))
      𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ) ω
      (fun p : ℂ × ComplexPoint D[X,I] => borelUnit p.1 • p.2) {p | p.1 ≠ 0} := by
    have hEq : (fun p : ℂ × ComplexPoint D[X,I] => borelUnit p.1 • p.2) = Prod.snd := by
      funext p
      exact htrivD (borelUnit p.1) p.2
    rw [hEq]
    exact contMDiff_snd.contMDiffOn
  have hholB : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ))
      𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) ω
      (fun p : ℂ × ComplexPoint Bl[X,I] => borelUnit p.1 • p.2) {p | p.1 ≠ 0} := by
    have hEq : (fun p : ℂ × ComplexPoint Bl[X,I] => borelUnit p.1 • p.2) = Prod.snd := by
      funext p
      exact htrivB (borelUnit p.1) p.2
    rw [hEq]
    exact contMDiff_snd.contMDiffOn
  refine ⟨?_, ?_⟩
  · exact finiteBorelAtlasOfHolomorphicAction (ComplexPoint D[X,I])
      h.ordinaryDivisorDimension hholD
  · exact finiteBorelAtlasOfHolomorphicAction (ComplexPoint Bl[X,I])
      h.ordinaryAmbientDimension hholB

end HodgeAtoms
