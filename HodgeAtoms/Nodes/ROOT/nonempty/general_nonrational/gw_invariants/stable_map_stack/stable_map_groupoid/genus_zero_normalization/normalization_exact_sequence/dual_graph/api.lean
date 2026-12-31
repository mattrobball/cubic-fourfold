module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Combinatorics.Graph.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms

noncomputable section

variable
    (k : Type) [Field k] [IsAlgClosed k] (D : Scheme)
    (rho : D ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    [IsReduced D] [IsProper rho]
    (hDim : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1)
    (hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
      ∀ [_hPrime : (rho x).asIdeal.IsPrime]
        [A : Algebra k (D.presheaf.stalk x)],
      A = RingHom.toAlgebra ((rho.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) (rho x)).inv.hom.comp
          (algebraMap k (Localization.AtPrime (rho x).asIdeal)))) →
      (Nonempty (AlgEquiv k
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x)) (PowerSeries k)) ∨
        Nonempty (AlgEquiv k
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x))
          (MvPowerSeries (Fin 2) k ⧸ Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
              Set (MvPowerSeries (Fin 2) k))))))


/-- Link incidence in the dual graph is exactly the branch and image-component relation. -/
theorem dualGraph_isLink_iff {q v w} :
    letI : LocallyOfFiniteType rho := (isProper_iff rho).1 ‹IsProper rho› |>.2.2
    (dualGraph k D rho hDim hCompleted).IsLink q v w ↔
      dualGraphIncidence k D rho
        (TauCeti.isPureDimensional_iff.mpr (fun Z hZ => by
          change topologicalKrullDim Z = 1
          exact hDim Z hZ))
        (generic_residue_field_coproduct_quasi_compact k D rho)
        (generic_residue_field_coproduct_quasi_separated k D rho) q v w :=
  (dualGraph.withIncidence k D rho hDim hCompleted).property q v w

end

end HodgeAtoms
