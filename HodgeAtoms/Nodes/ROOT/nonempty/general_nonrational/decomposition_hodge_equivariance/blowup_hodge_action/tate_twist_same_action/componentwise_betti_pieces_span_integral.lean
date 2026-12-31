module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism

public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- On an integral smooth projective complex scheme, the componentwise Hodge pieces span total
Betti cohomology. -/
@[blueprint "componentwise_betti_pieces_span_integral"]
theorem componentwiseBettiPiecesSpanIntegral (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    iSup (componentwiseBettiHodgePiece X) = ⊤ := by
  classical
  have hφ : ((DirectSum.lmap (fun k : ℕ =>
      cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap (𝟙 X))))).baseChange ℂ)
      = LinearMap.id := by
    have hcid : TopCat.ofHom (Point.continuousMap (𝟙 X))
        = 𝟙 (TopCat.of (ComplexPoint X)) := by
      have h1 : Point.continuousMap (𝟙 X) = ContinuousMap.id (ComplexPoint X) :=
        ContinuousMap.ext_iff.mpr (congrFun rfl)
      rw [h1]
      exact TopCat.ofHom_id
    simp [hcid, AlgebraicTopology.Singular.cohomologyMap_id, DirectSum.lmap_id,
      LinearMap.baseChange_id]
  have hle : ∀ pq : ℤ × ℤ, componentwiseBettiHodgePiece X pq ≤
      (canonicalRationalHodgeStructure X).piece pq := by
    intro pq t ht
    unfold componentwiseBettiHodgePiece at ht
    simp only [Submodule.mem_iInf] at ht
    have hmem := ht X (𝟙 X) (IsOpenImmersion.of_isIso (𝟙 X.left))
      (IsClosedImmersion.instOfIsIsoScheme (𝟙 X.left))
      (inferInstance : AlgebraicGeometry.IsIntegral X.left) (inferInstance : Smooth X.hom)
      (inferInstance : IsProjective X.hom)
    simpa [hφ] using hmem
  have hge : ∀ pq : ℤ × ℤ, (canonicalRationalHodgeStructure X).piece pq ≤
      componentwiseBettiHodgePiece X pq := by
    intro pq t ht
    unfold componentwiseBettiHodgePiece
    simp only [Submodule.mem_iInf]
    intro Y i _ _ hI hS hP
    let := hI
    let := hS
    let := hP
    have hpres :
        Submodule.map
          ((DirectSum.lmap (fun k : ℕ =>
            cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ)
          ((canonicalRationalHodgeStructure X).piece pq) ≤
        (canonicalRationalHodgeStructure Y).piece pq :=
      (_root_.HodgeAtoms.centerPullbackHodgeMorphism i).1 pq
    exact Submodule.mem_comap.mpr (hpres (Submodule.mem_map_of_mem ht))
  have heq : componentwiseBettiHodgePiece X = (canonicalRationalHodgeStructure X).piece :=
    funext fun pq => le_antisymm (hle pq) (hge pq)
  have htop : iSup (canonicalRationalHodgeStructure X).piece = ⊤ :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (canonicalRationalHodgeStructure X).isInternal).2
  rw [heq]
  exact htop

end HodgeAtoms.TwistInvariance
