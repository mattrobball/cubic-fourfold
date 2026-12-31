module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.natural_stage
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.natural_stage
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_presentation.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.rank_difference
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry HodgeAtoms.Stack
open AlgebraicTopology.Singular CartesianMonoidalCategory
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

/-- A natural rank-two stage at every level, including for empty stable-map stacks. -/
theorem exists_geometricRankTwoStage
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (ρ : G ⟶ T) (n s : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    [MulAction (Bool → ℂˣ) (ComplexPoint X.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint X.over)]
    (hAct : letI := CategoryTheory.Mod.scalarRestriction ρ.hom.hom X.over
      ∀ (g : 𝟙_ (Over S) ⟶ (G).X) (x : ComplexPoint X.over),
        (fun i : Bool => SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) g
          ⟨finTwoEquiv.symm i⟩) • x = lift g x ≫ γ[(G).X, X.over]) :
    ∃ stage : FiniteBorelDescendantStage PUnit.{1} n (2*s) (2*(2*s))
      (torusBorelApproximation Bool (ComplexPoint X.over) s)
      (torusBorelApproximation Bool PUnit.{1} s),
      stage.v PUnit.unit = gwVirtualDimension X n β ∧
      IsGeometricRankTwoStage X T hT ρ n s β stage := by
  obtain ⟨actS, ht, m, E, i, j, A, H, hn, hr, hv, hd, hs⟩ :=
    exists_standardMixedStableMapCone X T hT 2 ρ n β
      (fun {M} => stableMapAbsolutePOT_rankDifference X n β (M := M))
  let W := stableMapEquivariantChowStack X T hT n β ρ
  let d := W.toStackOver.chowDimension
  let a := mkStandardStablePair (k := ℂ) (r := 2) (d + 1) d (s + 1) (by omega)
  obtain ⟨hB, H', he⟩ := hs s
  obtain ⟨Y, cover, hy⟩ :=
    IsNaturalStableMapObstructionTheory.exists_associated_bundle hn hr hd a
  obtain ⟨stage, hv', hstage⟩ :=
    exists_rankTwoStagePresentation X T hT ρ n s β (d + 1) d (by omega) hAct Y cover hy
      ((W.comparisons (d + 1)).mixedDM a) _ hB (A.diagram.stage a) (A.stage a) i j H'
  refine ⟨stage, hv'.trans hv, ?_⟩
  unfold IsGeometricRankTwoStage
  exact ⟨actS, ht, m, E, i, j, A, H, hn, hr, hv, hd, hB, H', he, hstage⟩

end HodgeAtoms
