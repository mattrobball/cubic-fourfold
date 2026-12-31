module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import Mathlib.Topology.GDelta.MetrizableSpace

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Let `X` be a complex projective variety, `k m : ℕ`, `V : Fin m → Over (Spec ℂ)`, and for
each `j : Fin m` let `iⱼ : Vⱼ → X` be a closed immersion. Assume every `Vⱼ` is integral of
complex dimension `k`, and let `a : Fin m → ℚ`. For every `j : Fin m`, choose projective
birational resolutions `rⱼ : Yⱼ → Vⱼ` and `r′ⱼ : Y′ⱼ → Vⱼ` from smooth connected projective
`k`-folds. Then `Σⱼ aⱼ (iⱼ ∘ rⱼ)₊[Yⱼ]_ℚ = Σⱼ aⱼ (iⱼ ∘ r′ⱼ)₊[Y′ⱼ]_ℚ` in `H_{2k}(X(ℂ), ℚ)`;
hence the rational-cycle candidate is independent of every resolution choice, including the
empty presentation `m = 0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child3"]
theorem resolvedCycleCandidate_resolution_independent
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [IsProjective X.hom]
    (k m : ℕ)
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
    (a : Fin m → ℚ) :
    resolvedCycleCandidate X k m V i hVIntegral hVClosed hVDimension Y r hRProjective
        hRBirational hYIntegral hYSmooth hYProjective a =
      resolvedCycleCandidate X k m V i hVIntegral hVClosed hVDimension Y' r' hR'Projective
        hR'Birational hY'Integral hY'Smooth hY'Projective a := by
  -- Per-component equality of the pushforward terms, in the form used by
  -- `resolvedCycleCandidate`.
  have key : ∀ j : Fin m,
      homologyMap ℚ (2 * k)
        (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r j ≫ i j)))
        ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
          (TopCat.of (AlgebraicGeometry.ComplexPoint (Y j))) (2 * k)
          (Classical.choose (ExistsUnique.exists
            (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Y j)).2.2.2)))
      = homologyMap ℚ (2 * k)
        (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r' j ≫ i j)))
        ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
          (TopCat.of (AlgebraicGeometry.ComplexPoint (Y' j))) (2 * k)
          (Classical.choose (ExistsUnique.exists
            (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Y' j)).2.2.2))) := by
    intro j
    have : AlgebraicGeometry.IsIntegral (Y j).left := hYIntegral j
    have : AlgebraicGeometry.IsIntegral (Y' j).left := hY'Integral j
    have : ConnectedSpace (Y j).left := _hYConnected j
    have : ConnectedSpace (Y' j).left := _hY'Connected j
    have : SmoothOfRelativeDimension k (Y j).hom := hYSmooth j
    have : SmoothOfRelativeDimension k (Y' j).hom := hY'Smooth j
    have : IsProjective (Y j).hom := hYProjective j
    have : IsProjective (Y' j).hom := hY'Projective j
    have : AlgebraicGeometry.IsIntegral (V j).left := hVIntegral j
    have : IsProjective (r j).left := hRProjective j
    have : IsProjective (r' j).left := hR'Projective j
    have : IsClosedImmersion (i j).left := hVClosed j
    -- A closed subscheme of a projective scheme is projective.
    have hVProj : IsProjective (V j).hom := by
      rw [← Over.w (i j)]
      exact closedSubscheme_isProjective ℂ X.hom (i j).left
    have := hVProj
    -- Common refinement of the two resolutions.
    obtain ⟨W, q₁, q₂, hWInt, hWConn, hWSmooth, hWProj, _hWDim, hq₁Proj, hq₁Bir, hq₂Proj,
        hq₂Bir, hcomm⟩ :=
      resolution_common_refinement k (V j) (hVDimension j) (Y j) (Y' j) (r j) (r' j)
        (hRBirational j) (hR'Birational j)
    have : AlgebraicGeometry.IsIntegral W.left := hWInt
    have : ConnectedSpace W.left := hWConn
    have : SmoothOfRelativeDimension k W.hom := hWSmooth
    have : IsProjective W.hom := hWProj
    have : IsProjective q₁.left := hq₁Proj
    have : IsProjective q₂.left := hq₂Proj
    -- Pushforward equality for the pair of resolutions, given the refinement.
    have h := resolution_pushforward_eq_of_common_refinement k X (V j) (i j) (hVDimension j)
      (Y j) (Y' j) W (r j) (r' j) (hRBirational j) (hR'Birational j) q₁ q₂ hq₁Bir hq₂Bir hcomm
    -- The analytic fundamental class and the integral complex fundamental class are both
    -- the unique class with the given local images, so their chosen representatives agree.
    have hch : Classical.choose (ExistsUnique.exists
          (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Y j)).2.2.2)
        = Classical.choose (HodgeAtoms.integral_complex_fundamental_class k (Y j)) :=
      ExistsUnique.unique (HodgeAtoms.integral_complex_fundamental_class k (Y j))
        (Classical.choose_spec (ExistsUnique.exists
          (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Y j)).2.2.2))
        ((Classical.choose_spec (HodgeAtoms.integral_complex_fundamental_class k (Y j))).1)
    have hch' : Classical.choose (ExistsUnique.exists
          (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Y' j)).2.2.2)
        = Classical.choose (HodgeAtoms.integral_complex_fundamental_class k (Y' j)) :=
      ExistsUnique.unique (HodgeAtoms.integral_complex_fundamental_class k (Y' j))
        (Classical.choose_spec (ExistsUnique.exists
          (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Y' j)).2.2.2))
        ((Classical.choose_spec (HodgeAtoms.integral_complex_fundamental_class k (Y' j))).1)
    rw [← hch, ← hch'] at h
    exact h
  -- Unfold both candidates as finite sums and conclude by termwise equality.
  unfold resolvedCycleCandidate
  exact Finset.sum_congr rfl fun j _ => congrArg (a j • ·) (key j)

end HodgeAtoms
