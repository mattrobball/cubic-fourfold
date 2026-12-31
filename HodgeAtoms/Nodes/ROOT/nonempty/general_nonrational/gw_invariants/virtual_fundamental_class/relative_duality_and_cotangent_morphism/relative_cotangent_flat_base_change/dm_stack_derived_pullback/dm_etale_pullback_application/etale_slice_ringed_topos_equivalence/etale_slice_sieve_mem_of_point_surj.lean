module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack
universe u

/-- A sieve of étale arrows that covers every point is a covering sieve for the étale topology. -/
@[blueprint "etale_slice_sieve_mem_of_point_surj"]
theorem etaleTopology_sieve_mem_of_pointSurj {X : SchPseudofunctor.{u}}
    {Q : AlgebraicSpaceEtaleObject X} {S : CategoryTheory.Sieve Q}
    (hEtale : ∀ ⦃W : AlgebraicSpaceEtaleObject X⦄ (f : W ⟶ Q),
      S f → IsEtaleSpaceHom (EtaleSiteHom.φ f))
    (hPoints : ∀ x : Points Q.V.obj,
      ∃ (W : AlgebraicSpaceEtaleObject X) (f : W ⟶ Q),
        S f ∧ ∃ y : Points W.V.obj, Points.map (EtaleSiteHom.φ f).hom y = x) :
    S ∈ etaleTopology X Q := by
  have hPre : S.arrows ∈ etalePrecoverage X Q := by
    change (∀ ⦃W : AlgebraicSpaceEtaleObject X⦄ (f : W ⟶ Q),
        S f → IsEtaleSpaceHom (EtaleSiteHom.φ f)) ∧
      ∀ x : Points Q.V.obj,
        ∃ (W : AlgebraicSpaceEtaleObject X) (f : W ⟶ Q),
          S f ∧ ∃ y : Points W.V.obj, Points.map (EtaleSiteHom.φ f).hom y = x
    exact ⟨hEtale, hPoints⟩
  change S ∈ (etalePrecoverage X).toGrothendieck Q
  rw [← Sieve.generate_sieve S]
  exact Precoverage.generate_mem_toGrothendieck hPre

end HodgeAtoms.Stack
