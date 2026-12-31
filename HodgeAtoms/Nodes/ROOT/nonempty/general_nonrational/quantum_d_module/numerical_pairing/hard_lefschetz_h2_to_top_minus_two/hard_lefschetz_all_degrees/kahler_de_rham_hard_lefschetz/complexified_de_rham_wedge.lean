module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.Algebra
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public section

namespace HodgeAtoms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- Wedge by a real de Rham class on complex de Rham cohomology, defined by scalar extension. -/
@[blueprint "complexified_de_rham_wedge"]
noncomputable
def complexifiedDeRhamWedge (p q : ℕ) (a : TauCeti.deRhamCohomology I M p) :
    TauCeti.complexDeRhamCohomology I M q →ₗ[ℂ]
      TauCeti.complexDeRhamCohomology I M (p + q) :=
  let eqQ := TauCeti.complexDeRhamCohomology.complexificationEquiv (I := I) (M := M) q
  let eqPQ := TauCeti.complexDeRhamCohomology.complexificationEquiv (I := I) (M := M) (p + q)
  let wedge := TauCeti.deRhamCohomology.wedge I M p q a
  let incl := (TensorProduct.mk ℝ ℂ _ (1 : ℂ)).comp wedge
  let extended := incl.liftBaseChange ℂ
  eqPQ.toLinearMap.comp (extended.comp eqQ.symm.toLinearMap)

end HodgeAtoms
