module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.base_pullback_integral_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_piece_restriction

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Pullback preserves the componentwise Hodge pieces when tested on an integral smooth
projective target component. -/
@[blueprint "base_pullback_integral_target"]
theorem basePullbackIntegralTarget
    (X Xtilde Y : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom]
    [Smooth Xtilde.hom] [IsProjective Xtilde.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (φ : Xtilde ⟶ X) (i : Y ⟶ Xtilde) :
    ∀ pq : ℤ × ℤ,
      (componentwiseBettiHodgePiece X pq).map
        (((DirectSum.lmap (fun k : ℕ =>
          cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ) ∘ₗ
          ((DirectSum.lmap (fun k : ℕ =>
            cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap φ)))).baseChange ℂ)) ≤
        (canonicalRationalHodgeStructure Y).piece pq := by
  let pull {W V : Over (Spec (CommRingCat.of ℂ))} (f : W ⟶ V) :
      (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint V)) k : Type))) →ₗ[ℂ]
        (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint W)) k : Type))) :=
    (DirectSum.lmap (fun k : ℕ =>
      cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f)))).baseChange ℂ
  have hcomp {A B C : Over (Spec (CommRingCat.of ℂ))} (f : A ⟶ B) (gg : B ⟶ C) :
      pull (f ≫ gg) = pull f ∘ₗ pull gg := by
    have htop : TopCat.ofHom (Point.continuousMap (f ≫ gg)) =
        TopCat.ofHom (Point.continuousMap f) ≫ TopCat.ofHom (Point.continuousMap gg) := by
      ext1
      rfl
    have hcoh : ∀ k : ℕ,
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap (f ≫ gg))) =
          (cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f))).comp
            (cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap gg))) := by
      intro k
      rw [htop]
      exact cohomologyMap_comp ℚ k
        (TopCat.ofHom (Point.continuousMap f))
        (TopCat.ofHom (Point.continuousMap gg))
    have hlmap :
        DirectSum.lmap (fun k : ℕ =>
            cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap (f ≫ gg)))) =
          DirectSum.lmap (fun k : ℕ =>
              cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f))) ∘ₗ
            DirectSum.lmap (fun k : ℕ =>
              cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap gg))) := by
      rw [funext hcoh]
      exact DirectSum.lmap_comp
        (fun k : ℕ => cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap gg)))
        (fun k : ℕ => cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f)))
    show (DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap (f ≫ gg))))).baseChange ℂ =
      ((DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f)))).baseChange ℂ) ∘ₗ
      ((DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap gg)))).baseChange ℂ)
    rw [hlmap]
    exact LinearMap.baseChange_comp
      (DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap gg))))
      (DirectSum.lmap (fun k : ℕ =>
        cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f))))
  intro pq
  obtain ⟨Z, j, g, hjO, hjC, hZint, hZsm, hZproj, hfac⟩ :=
    basePullbackIntegralComponent X Y (i ≫ φ)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  have hxZ :=
    componentwiseBettiPiece_le_restriction X pq Z j hjO hjC hZint hZsm hZproj hx
  have hyZ :=
    (@centerPullbackHodgeMorphism Y Z g
        (inferInstance : AlgebraicGeometry.IsIntegral Y.left) (inferInstance : Smooth Y.hom)
        (inferInstance : IsProjective Y.hom) hZint hZsm hZproj).1 pq
      (Submodule.mem_map_of_mem hxZ)
  have heq : (pull i ∘ₗ pull φ) x = pull g (pull j x) := by
    rw [← hcomp i φ, ← hfac, hcomp g j, LinearMap.comp_apply]
  rw [heq]
  exact hyZ

end HodgeAtoms
