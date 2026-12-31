module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_sheaf_to_singular_cohomology_equiv
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Field.ULift
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.Topology.Sheaves.Flasque.Basic
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_sheaf_to_singular_cohomology_equiv.hodge_pullback
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv.pullback.api

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- Under an isomorphism of smooth projective complex fourfolds over `ℂ`, the rational
Hodge classes and the sheaf-to-singular comparison correspond contravariantly: there is a
linear equivalence of rational constant-sheaf cohomology pulling Hodge classes back, and the
sheaf-to-singular comparison intertwines it with the singular-cohomology pullback. -/
@[blueprint "fourfold_hodge_transport_of_iso"]
theorem fourfoldHodgeTransport_of_iso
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
    (e : V ≅ W) :
    ∃ a : H^4(W; ℚ) ≃ₗ[ℚ] H^4(V; ℚ),
      (∀ w ∈ hodgeClasses ℚ W 2, a w ∈ hodgeClasses ℚ V 2) ∧
      ∀ w, fourfoldSheafToSingularCohomologyEquiv V 4 (a w) =
        fourfoldIsoSingularCohomologyEquiv V W 4 e
          (fourfoldSheafToSingularCohomologyEquiv W 4 w) := by
  refine ⟨(fourfoldSheafToSingularCohomologyEquiv W 4).trans
    ((fourfoldIsoSingularCohomologyEquiv V W 4 e).trans
      (fourfoldSheafToSingularCohomologyEquiv V 4).symm), fun w hw => ?_, fun w => ?_⟩
  · have h := fourfoldSheafToSingular_pullback_mem_hodgeClasses W V e.hom 2 w
      (by with_reducible_and_instances exact hw)
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      fourfoldIsoSingularCohomologyEquiv_eq_pullback]
    with_reducible_and_instances exact h
  · simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

end HodgeAtoms
