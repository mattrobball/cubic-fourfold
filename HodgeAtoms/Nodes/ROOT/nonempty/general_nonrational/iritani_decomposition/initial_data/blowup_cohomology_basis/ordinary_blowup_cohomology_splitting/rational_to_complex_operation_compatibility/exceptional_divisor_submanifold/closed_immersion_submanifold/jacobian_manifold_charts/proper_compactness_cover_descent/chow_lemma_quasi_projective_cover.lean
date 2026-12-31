module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import StacksFrontier.AlgebraicGeometry.Segre.ChartSurjective

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Chow's lemma gives a proper surjective domination by a quasi-projective scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.proper_analytic_points_compact.proper_compactness_cover_descent.chow_lemma_quasi_projective_cover"]
theorem chow_lemma_quasi_projective_cover
    (A : Type u) [CommRing A] [IsNoetherianRing A] (Y : Scheme.{u}) (f : Y ⟶ Spec (.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (T : Scheme.{u}) (g : T ⟶ Y), IsProper g ∧ Surjective g ∧
      ∃ (n : ℕ) (j : T ⟶ ℙ(Fin (n + 1); Spec (.of A))),
        IsImmersion j ∧
        j ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (.of A)) = g ≫ f := by
  obtain ⟨n, T, g, j, _, hg_prop, hg_surj, hj_imm, hcomm, _, _⟩ :=
    Stacks.AlgebraicGeometry.hasDenseChowModification f
  exact ⟨T, g, hg_prop, hg_surj, n, j, hj_imm, hcomm.symm⟩

end HodgeAtoms
