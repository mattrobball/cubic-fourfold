module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_hodge_transport_of_iso
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.hodge_algebraic

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- Algebraicity of rational degree-four Hodge classes transports along an isomorphism of smooth
projective complex fourfolds over `ℂ`. -/
@[blueprint "fourfold_hodge_algebraic_of_iso"]
theorem fourfoldHodgeAlgebraic_of_iso
    (V : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left]
    [IsLocallyNoetherian V.left] [IsProjective V.hom]
    [LocallyOfFiniteType V.hom]
    [Smooth V.hom] [SmoothOfRelativeDimension 4 V.hom]
    [T2Space (ComplexPoint V)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint V), ParacompactSpace U]
    (W : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral W.left]
    [IsLocallyNoetherian W.left] [IsProjective W.hom]
    [LocallyOfFiniteType W.hom]
    [Smooth W.hom] [SmoothOfRelativeDimension 4 W.hom]
    [T2Space (ComplexPoint W)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint W), ParacompactSpace U]
    (e : V.left ≅ W.left) (he : e.hom ≫ W.hom = V.hom)
    (hV : FourfoldHodgeAlgebraic V) : FourfoldHodgeAlgebraic W := by
  classical
  letI : LocallyOfFiniteType (V.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType V.hom)
  letI : LocallyOfFiniteType (W.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType W.hom)
  let eOver : V ≅ W := Over.isoMk e he
  obtain ⟨a, ha, heq⟩ := fourfoldHodgeTransport_of_iso V W eOver
  have hV' : (hodgeClasses ℚ V 2).map
        (fourfoldSheafToSingularCohomologyEquiv V 4).toLinearMap ≤
      LinearMap.range (projectiveCohomologicalClass V 4 2) := hV
  have hW : (hodgeClasses ℚ W 2).map
        (fourfoldSheafToSingularCohomologyEquiv W 4).toLinearMap ≤
      LinearMap.range (projectiveCohomologicalClass W 4 2) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
    have hv : (fourfoldSheafToSingularCohomologyEquiv V 4).toLinearMap (a w) ∈
        LinearMap.range (projectiveCohomologicalClass V 4 2) := by
      exact hV' (Submodule.mem_map_of_mem (ha w hw))
    have h2 := fourfoldCycleTransport_of_iso V W eOver
    have h3 : (fourfoldIsoSingularCohomologyEquiv V W 4 eOver).symm.toLinearMap
          (fourfoldSheafToSingularCohomologyEquiv V 4 (a w)) ∈
        Submodule.map ((fourfoldIsoSingularCohomologyEquiv V W 4 eOver).symm.toLinearMap)
          (LinearMap.range (projectiveCohomologicalClass V 4 2)) :=
      Submodule.mem_map_of_mem hv
    rw [heq w] at h3
    simpa using h2 h3
  exact hW

end HodgeAtoms
