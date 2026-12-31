module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular

namespace HodgeAtoms

/-- For every integral projective complex variety `X`, every natural number `k`, every finite
family of integral closed subvarieties `V j ⊆ X` of dimension `k`, and every family of projective
birational maps `r j : Y j → V j` from smooth projective varieties, the finite rational linear
combination of the pushforwards to `X(ℂ)` of the complex-oriented fundamental classes of the
`Y j` is unchanged when each `Y j` and `r j` is replaced by any other such resolution. This is
universally quantified over the finite cardinality and all input data, including the empty family.
The theorem below also states the corresponding single-component equality in
`H_{2k}(X(ℂ), ℚ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence"]
theorem resolution_independence
    (k : ℕ)
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [IsProjective X.hom] :
    (∀ (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left]
      (ι : V ⟶ X) [IsClosedImmersion ι.left]
      (hVDim : topologicalKrullDim V.left = (k : WithBot ℕ∞))
      (Y₁ Y₂ : Over (Spec (CommRingCat.of ℂ)))
      [AlgebraicGeometry.IsIntegral Y₁.left] [AlgebraicGeometry.IsIntegral Y₂.left]
      [ConnectedSpace Y₁.left] [ConnectedSpace Y₂.left]
      [SmoothOfRelativeDimension k Y₁.hom] [SmoothOfRelativeDimension k Y₂.hom]
      [IsProjective Y₁.hom] [IsProjective Y₂.hom]
      (r₁ : Y₁ ⟶ V) (r₂ : Y₂ ⟶ V)
      [IsProjective r₁.left] [IsProjective r₂.left]
      (hr₁ : Scheme.BirationalOver r₁.left (𝟙 V.left))
      (hr₂ : Scheme.BirationalOver r₂.left (𝟙 V.left)),
      let c₁ := Classical.choose (integral_complex_fundamental_class k Y₁)
      let c₂ := Classical.choose (integral_complex_fundamental_class k Y₂)
      let ρ : ℤ →+* ℚ := Int.castRingHom ℚ
      let a₁ := ((generalChainCoefficientChange).1 ρ).2.2.2.1
        (TopCat.of (ComplexPoint Y₁)) (2 * k) c₁
      let a₂ := ((generalChainCoefficientChange).1 ρ).2.2.2.1
        (TopCat.of (ComplexPoint Y₂)) (2 * k) c₂
      homologyMap ℚ (2 * k) (complexAnalytification.map (r₁ ≫ ι)) a₁ =
        homologyMap ℚ (2 * k) (complexAnalytification.map (r₂ ≫ ι)) a₂) ∧
    ∀ (m : ℕ)
      (V : Fin m → Over (Spec (CommRingCat.of ℂ)))
      (i : ∀ j, V j ⟶ X)
      (hVIntegral : ∀ j, AlgebraicGeometry.IsIntegral (V j).left)
      (hVClosed : ∀ j, IsClosedImmersion (i j).left)
      (hVDimension : ∀ j, topologicalKrullDim (V j).left = (k : WithBot ℕ∞))
      (Y Y' : Fin m → Over (Spec (CommRingCat.of ℂ)))
      (r : ∀ j, Y j ⟶ V j) (r' : ∀ j, Y' j ⟶ V j)
      (hRProjective : ∀ j, IsProjective (r j).left)
      (hR'Projective : ∀ j, IsProjective (r' j).left)
      (hRBirational : ∀ j,
        Scheme.BirationalOver (r j).left (𝟙 (V j).left))
      (hR'Birational : ∀ j,
        Scheme.BirationalOver (r' j).left (𝟙 (V j).left))
      (hYIntegral : ∀ j, AlgebraicGeometry.IsIntegral (Y j).left)
      (hY'Integral : ∀ j, AlgebraicGeometry.IsIntegral (Y' j).left)
      (_hYConnected : ∀ j, ConnectedSpace (Y j).left)
      (_hY'Connected : ∀ j, ConnectedSpace (Y' j).left)
      (hYSmooth : ∀ j, SmoothOfRelativeDimension k (Y j).hom)
      (hY'Smooth : ∀ j, SmoothOfRelativeDimension k (Y' j).hom)
      (hYProjective : ∀ j, IsProjective (Y j).hom)
      (hY'Projective : ∀ j, IsProjective (Y' j).hom)
      (a : Fin m → ℚ),
      resolvedCycleCandidate X k m V i hVIntegral hVClosed hVDimension Y r hRProjective
          hRBirational hYIntegral hYSmooth hYProjective a =
        resolvedCycleCandidate X k m V i hVIntegral hVClosed hVDimension Y' r' hR'Projective
          hR'Birational hY'Integral hY'Smooth hY'Projective a := by
  constructor
  · intro V hVIntegral ι hVClosed hVDim Y₁ Y₂ hY₁Integral hY₂Integral hY₁Connected hY₂Connected
      hY₁Smooth hY₂Smooth hY₁Projective hY₂Projective r₁ r₂ hR₁Projective hR₂Projective hr₁ hr₂
    -- A closed subscheme of a projective scheme is projective, so the common-refinement
    -- lemma applies, and pushforward along the two resolutions agrees.
    have : IsProjective V.hom := by
      rw [← Over.w ι]
      exact closedSubscheme_isProjective ℂ X.hom ι.left
    obtain ⟨W, q₁, q₂, hWInt, hWConn, hWSmooth, hWProj, _hWDim, hq₁Proj, hq₁Bir, hq₂Proj, hq₂Bir,
        hcomm⟩ :=
      resolution_common_refinement k V hVDim Y₁ Y₂ r₁ r₂ hr₁ hr₂
    have : AlgebraicGeometry.IsIntegral W.left := hWInt
    have : ConnectedSpace W.left := hWConn
    have : SmoothOfRelativeDimension k W.hom := hWSmooth
    have : IsProjective W.hom := hWProj
    have : IsProjective q₁.left := hq₁Proj
    have : IsProjective q₂.left := hq₂Proj
    exact resolution_pushforward_eq_of_common_refinement k X V ι hVDim Y₁ Y₂ W r₁ r₂ hr₁ hr₂ q₁ q₂
      hq₁Bir hq₂Bir hcomm
  · intro m V i hVIntegral hVClosed hVDimension Y Y' r r' hRProjective hR'Projective hRBirational
      hR'Birational hYIntegral hY'Integral hYConnected hY'Connected hYSmooth hY'Smooth hYProjective
      hY'Projective a
    exact resolvedCycleCandidate_resolution_independent X k m V i hVIntegral hVClosed hVDimension Y
      Y' r r' hRProjective hR'Projective hRBirational hR'Birational hYIntegral hY'Integral
      hYConnected hY'Connected hYSmooth hY'Smooth hYProjective hY'Projective a

end HodgeAtoms
