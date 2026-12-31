module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
import TauCeti.Geometry.Hodge.Graded
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.de_rham_hypercohomology_finite_dimensional
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_above_degree_eq_bot
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_finrank_eq_sum_graded
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_graded_piece_finrank_le_dolbeault
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_antitone

/-!
# Frölicher dimension upper bound for the Hodge filtration

The bound sums the estimates on the graded quotients of the filtration induced by
truncating the holomorphic de Rham complex below form degree `r`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The image of degree-`n` hypercohomology of the holomorphic de Rham complex truncated
below form degree `r` in full holomorphic de Rham hypercohomology has complex dimension at
most the sum of the Dolbeault dimensions over `a + b = n` with `r ≤ a`. -/
@[blueprint "hodge_filtration_finrank_le_dolbeault"]
theorem hodgeFiltration_finrank_le_dolbeault
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (r n : ℕ) :
    Module.finrank ℂ (hodgeFiltrationComplexSubmodule X (r : ℤ) (n : ℤ)) ≤
      ∑ i ∈ (Finset.antidiagonal n).filter (fun ij => r ≤ ij.1),
        Module.finrank ℂ (TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ i.1 i.2) := by
  letI : FiniteDimensional ℂ (DeRhamHypercohomology X (n : ℤ)) :=
    HodgeAtoms.finiteDimensional_deRhamHypercohomology X n
  have htop : hodgeFiltrationComplexSubmodule X ((n + 1 : ℕ) : ℤ) (n : ℤ) = ⊥ :=
    HodgeAtoms.hodgeFiltration_above_degree_eq_bot X ((n + 1 : ℕ) : ℤ) (n : ℤ) (by omega)
  calc
    Module.finrank ℂ (hodgeFiltrationComplexSubmodule X (r : ℤ) (n : ℤ)) =
        ∑ i ∈ (Finset.antidiagonal n).filter (fun ij => r ≤ ij.1),
          Module.finrank ℂ (hodgeFiltrationComplexSubmodule X (i.1 : ℤ) (n : ℤ) ⧸
            (hodgeFiltrationComplexSubmodule X ((i.1 + 1 : ℕ) : ℤ) (n : ℤ)).comap
              (hodgeFiltrationComplexSubmodule X (i.1 : ℤ) (n : ℤ)).subtype) :=
      HodgeAtoms.hodgeFiltration_finrank_eq_sum_graded
        (fun p : ℕ => hodgeFiltrationComplexSubmodule X (p : ℤ) (n : ℤ))
        (fun _ _ hpq => HodgeAtoms.hodgeFiltration_antitone X (by exact_mod_cast hpq) (n : ℤ))
        r n htop
    _ ≤
        ∑ i ∈ (Finset.antidiagonal n).filter (fun ij => r ≤ ij.1),
          Module.finrank ℂ (TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ i.1 i.2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hsum : i.1 + i.2 = n :=
        Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hi).1
      rw [← hsum]
      have h := HodgeAtoms.hodgeFiltration_gradedPiece_finrank_le_dolbeault X d i.1 i.2
      have e : -(-(i.1 : ℤ) - 1) = ((i.1 + 1 : ℕ) : ℤ) := by push_cast; ring
      have key : ∀ a b a' b' : ℤ, a = a' → b = b' →
          Module.finrank ℂ (hodgeFiltrationComplexSubmodule X a ((i.1 + i.2 : ℕ) : ℤ) ⧸
            (hodgeFiltrationComplexSubmodule X b ((i.1 + i.2 : ℕ) : ℤ)).comap
              (hodgeFiltrationComplexSubmodule X a ((i.1 + i.2 : ℕ) : ℤ)).subtype) =
          Module.finrank ℂ (hodgeFiltrationComplexSubmodule X a' ((i.1 + i.2 : ℕ) : ℤ) ⧸
            (hodgeFiltrationComplexSubmodule X b' ((i.1 + i.2 : ℕ) : ℤ)).comap
              (hodgeFiltrationComplexSubmodule X a' ((i.1 + i.2 : ℕ) : ℤ)).subtype) := by
        rintro _ _ _ _ rfl rfl
        rfl
      exact (key _ _ _ _ (neg_neg _) e).symm.trans_le h

end HodgeAtoms
