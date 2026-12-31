module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Betti pullback remains in its cohomological degree after transport to de Rham cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism.child2.preserves_degree"]
theorem centerPullbackFilteredDeRham_preserves_degree
    {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y)
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (G : (⨁ k : ℕ, DeRhamHypercohomology Y (k : ℤ)) →ₗ[ℂ]
      (⨁ k : ℕ, DeRhamHypercohomology X (k : ℤ)))
    (hG : ∀ z : ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)),
      totalBettiToDeRham X
          (((DirectSum.lmap (fun k : ℕ =>
            cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f)))).baseChange ℂ) z) =
        G (totalBettiToDeRham Y z))
    (n : ℕ) (a : DeRhamHypercohomology Y (n : ℤ)) :
    G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n
        a) =
      DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
        (DirectSum.component ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ)) n
          (G (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology Y (k : ℤ)) n a))) := by
  let S (T : Over (Spec (CommRingCat.of ℂ))) (k : ℕ) := (Cohomology ℚ (TopCat.of (ComplexPoint T)) k : Type)
  let E (T : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral T.left] [Smooth T.hom] (k : ℕ) :=
    DeRhamHypercohomology T (k : ℤ)
  let pb (k : ℕ) : S Y k →ₗ[ℚ] S X k :=
    cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f))
  have hy : DirectSum.lof ℂ ℕ (E Y) n a ∈ LinearMap.range
      ((totalBettiToDeRham Y).comp ((DirectSum.lof ℚ ℕ (S Y) n).baseChange ℂ)) := by
    rw [totalBettiToDeRham_degree_range]
    exact ⟨a, rfl⟩
  obtain ⟨t, ht⟩ := hy
  have hnat : (DirectSum.lmap pb).comp (DirectSum.lof ℚ ℕ (S Y) n) =
      (DirectSum.lof ℚ ℕ (S X) n).comp (pb n) := by
    apply LinearMap.ext
    intro v
    exact DirectSum.lmap_lof pb n v
  have hnatC := congrArg (fun F : S Y n →ₗ[ℚ] (⨁ k, S X k) => F.baseChange ℂ) hnat
  simp only [LinearMap.baseChange_comp] at hnatC
  have hx : G (DirectSum.lof ℂ ℕ (E Y) n a) ∈ (DirectSum.lof ℂ ℕ (E X) n).range := by
    rw [← ht, LinearMap.comp_apply, ← hG, ← totalBettiToDeRham_degree_range]
    refine ⟨(pb n).baseChange ℂ t, ?_⟩
    exact congrArg (totalBettiToDeRham X) (DFunLike.congr_fun hnatC t).symm
  obtain ⟨b, hb⟩ := hx
  rw [← hb, DirectSum.component.lof_self]

end HodgeAtoms
