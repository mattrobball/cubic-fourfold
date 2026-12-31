module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_comap_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_comap_subscheme_rank_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.projective_space_cohomology_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.pullback_dual_euler_degree_eq_finrank_comap
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Order.Int.ConditionallyCompleteOrder
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.EquivalenceRelation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The deformation exceptional line bundle has degree minus one on the lifted center fiber. -/
@[blueprint "blowup_strict_fiber_pullback_euler_degree"]
theorem blowupStrictFiberPullbackEulerDegree
    {K : Type} [Field K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (z : S[K] ⟶ I.subscheme)
    (f : (Pline[S[K]]).left ⟶ C[X,I].blowUp)
    (h₁ : f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left =
        ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ I.subschemeι)
    (h₂ : f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left = 𝟙 _) :
    ((InvertibleSheaf.pullback f).obj g.deformationCartier.toInvertibleSheaf.dual).eulerDegree K = 1 := by
  have hC1 := blowupStrictFiberComapCartier X I model g z f h₁ h₂
  have hC2 := blowupStrictFiberComapSubschemeRankOne X I model g z f h₁ h₂
  obtain ⟨hC2fin, hC2rank⟩ := hC2
  haveI := hC2fin
  obtain ⟨hfin0, hfin1⟩ := projectiveSpaceCohomologyFinite K
  haveI := hfin0
  haveI := hfin1
  obtain ⟨s⟩ : Nonempty (Spec (.of K)) := inferInstance
  have h3 := pullbackDualEulerDegreeEqFinrankComap (k := K) f C[X,I].exceptionalDivisor
    g.deformationCartier hC1 s
  rw [hC2rank s] at h3
  simpa using h3

end HodgeAtoms.BlowupCoefficientRings
