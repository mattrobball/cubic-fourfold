module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.graph_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.resolve

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Let `V` be an integral projective variety over `ℂ` of complex dimension `k`, and let
`r₁ : Y₁ → V` and `r₂ : Y₂ → V` be projective birational resolutions from smooth connected
projective varieties of dimension `k`. Then there exist a smooth connected projective variety
`W` over `ℂ` of dimension `k` and projective birational morphisms `q₁ : W → Y₁` and
`q₂ : W → Y₂` such that `r₁ ∘ q₁ = r₂ ∘ q₂` as morphisms `W → V`. The construction is the
closure of a common dense open in `Y₁ ×_V Y₂` followed by resolution of that integral
projective closure. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1"]
theorem resolution_common_refinement
    (k : ℕ)
    (V : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral V.left] [IsProjective V.hom]
    (hVDim : topologicalKrullDim V.left = (k : WithBot ℕ∞))
    (Y₁ Y₂ : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y₁.left] [AlgebraicGeometry.IsIntegral Y₂.left]
    [ConnectedSpace Y₁.left] [ConnectedSpace Y₂.left]
    [SmoothOfRelativeDimension k Y₁.hom] [SmoothOfRelativeDimension k Y₂.hom]
    [IsProjective Y₁.hom] [IsProjective Y₂.hom]
    (r₁ : Y₁ ⟶ V) (r₂ : Y₂ ⟶ V)
    [IsProjective r₁.left] [IsProjective r₂.left]
    (hr₁ : Scheme.BirationalOver r₁.left (𝟙 V.left))
    (hr₂ : Scheme.BirationalOver r₂.left (𝟙 V.left)) :
    ∃ (W : Over (Spec (CommRingCat.of ℂ))) (q₁ : W ⟶ Y₁) (q₂ : W ⟶ Y₂),
      AlgebraicGeometry.IsIntegral W.left ∧ ConnectedSpace W.left ∧
      SmoothOfRelativeDimension k W.hom ∧ IsProjective W.hom ∧
      topologicalKrullDim W.left = (k : WithBot ℕ∞) ∧
      IsProjective q₁.left ∧ Scheme.BirationalOver q₁.left (𝟙 Y₁.left) ∧
      IsProjective q₂.left ∧ Scheme.BirationalOver q₂.left (𝟙 Y₂.left) ∧
      q₁ ≫ r₁ = q₂ ≫ r₂ := by
  obtain ⟨G, p₁, p₂, j, U, s₁, s₂, q, u, hGInt, hGConn, hGProj, hGDim,
    hp₁Proj, hp₁Bir, hp₂Proj, hp₂Bir, hjClosed, hjFst, hjSnd, hUDense,
    hs₁Open, hs₂Open, hs₁r, hs₂r, hqFst, hqSnd, huOpen, huDense, huj,
    hclosure, hcomm⟩ :=
    resolution_graph_closure k V hVDim Y₁ Y₂ r₁ r₂ hr₁ hr₂
  have : AlgebraicGeometry.IsIntegral G.left := hGInt
  have : ConnectedSpace G.left := hGConn
  have : IsProjective G.hom := hGProj
  have : IsProjective p₁.left := hp₁Proj
  have : IsProjective p₂.left := hp₂Proj
  obtain ⟨W, s, q₁, q₂, hWInt, hWConn, hWSmooth, hWProj, hWDim,
      hsProj, hsBir, hq₁Proj, hq₁Bir, hq₂Proj, hq₂Bir, hq₁comp, hq₂comp⟩ :=
    resolution_of_graph_closure k Y₁ Y₂ G hGDim p₁ p₂ hp₁Bir hp₂Bir
  refine ⟨W, q₁, q₂, hWInt, hWConn, hWSmooth, hWProj, hWDim,
    hq₁Proj, hq₁Bir, hq₂Proj, hq₂Bir, ?_⟩
  calc
    q₁ ≫ r₁ = (s ≫ p₁) ≫ r₁ := by rw [hq₁comp]
    _ = s ≫ (p₁ ≫ r₁) := Category.assoc _ _ _
    _ = s ≫ (p₂ ≫ r₂) := congrArg (fun f => s ≫ f) hcomm
    _ = (s ≫ p₂) ≫ r₂ := (Category.assoc _ _ _).symm
    _ = q₂ ≫ r₂ := by rw [hq₂comp]

end HodgeAtoms
