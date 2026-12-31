module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- A commuting comparison square with quasi-isomorphic vertical maps transports a filtered
hypercohomology witness to the actual holomorphic Hodge filtration. -/
@[blueprint "holomorphic_de_rham_filtered_range_transport"]
theorem holomorphicDeRhamFilteredRangeTransport
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom] (p n : ℤ)
    {A F : CochainComplex (AnalyticAdditiveSheaf X) ℤ}
    (u : Ω•(X) ⟶ A) (v : hodgeFilteredDeRhamComplex X p ⟶ F) (i : F ⟶ A)
    [QuasiIso u] [QuasiIso v]
    (hcomm : hodgeFilteredDeRhamInclusion X p ≫ u = v ≫ i)
    (ξ : DeRhamHypercohomology X n) (η : ℍ^n(X; F))
    (hη : hypercohomologyMap X u n ξ = hypercohomologyMap X i n η) :
    ∃ ζ : FilteredDeRhamHypercohomology X p n, filteredToDeRhamCohomology X p n ζ = ξ := by
  have hu : Function.Injective (hypercohomologyMap X u n) :=
    (Localization.SmallShiftedHom.postcompEquiv u
      (by change QuasiIso u; infer_instance) (a := n)).injective
  have hv : Function.Surjective (hypercohomologyMap X v n) :=
    (Localization.SmallShiftedHom.postcompEquiv v
      (by change QuasiIso v; infer_instance) (a := n)).surjective
  obtain ⟨ζ, hζ⟩ := hv η
  refine ⟨ζ, hu ?_⟩
  change hypercohomologyMap X u n
    (hypercohomologyMap X (hodgeFilteredDeRhamInclusion X p) n ζ) = _
  rw [← hypercohomologyMap_comp_apply, hcomm, hypercohomologyMap_comp_apply, hζ, hη]

end HodgeAtoms
