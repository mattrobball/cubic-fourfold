module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_integral_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular

namespace HodgeAtoms

/-- A normalized projection of an orientation's fundamental class determines its local
orientation class after converting Tau Ceti's local homology to relative homology. -/
@[blueprint "holomorphic_regular_point_local_index.projected_fundamental_class_local_orientation"]
theorem projected_fundamental_class_local_orientation
    (k : ℕ) (M : Type)
    [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (Fin k → ℂ) M]
    [ChartedSpace (Fin (2 * k) → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin (2 * k) → ℝ) (2 * k))
    (φ : OpenPartialHomeomorph M (Fin k → ℂ))
    (x : M) (hx : x ∈ φ.source)
    (hfund : (relativeHomologyProjection ℤ (pointComplementPair x) (2 * k)).hom
      ((TauCeti.uliftIntHomologyIso (TopCat.of M) (2 * k)).hom
        (o.fundamentalClass (Module.finrank_fin_fun ℝ))) = chartLocalClass k φ x hx) :
    (relativeHomologyULiftIntegralIso (pointComplementPair x) (2 * k)).hom
      (o x).val = chartLocalClass k φ x hx := by
  let n := 2 * k
  let P := pointComplementPair x
  let c := o.fundamentalClass (Module.finrank_fin_fun ℝ)
  have hlocal :
      P.singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) n c = (o x).val := by
    have h := o.singularHomologyToLocalHomology_fundamentalClass
      (Module.finrank_fin_fun ℝ) x
    rw [TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ] at h
    exact h
  have hprojection :
      (TauCeti.uliftIntHomologyIso (TopCat.of M) n).hom ≫ relativeHomologyProjection ℤ P n =
        P.singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≫
          (relativeHomologyULiftIntegralIso P n).hom :=
    proper_degree_integral_projection P n
  have hcomparison :
      (relativeHomologyProjection ℤ P n).hom
          ((TauCeti.uliftIntHomologyIso (TopCat.of M) n).hom c) =
        (relativeHomologyULiftIntegralIso P n).hom
          (P.singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) n c) :=
    ConcreteCategory.congr_hom hprojection c
  rw [hlocal] at hcomparison
  exact hcomparison.symm.trans hfund

end HodgeAtoms
