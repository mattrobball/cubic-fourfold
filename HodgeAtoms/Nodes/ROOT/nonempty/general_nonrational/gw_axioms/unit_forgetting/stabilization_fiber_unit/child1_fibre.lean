module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Cohomology.Basic

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

namespace HodgeAtoms

/-- The ordinary node locus of a proper reduced curve over an algebraically closed field,
each of whose irreducible components has dimension one and whose closed points have the
smooth or ordinary-node completed local ring alternatives, is finite. -/
theorem stabilizationFibre_finite_node_locus
    (K : Type) [Field K] [IsAlgClosed K] (D : Scheme)
    (rho : D ⟶ Spec (CommRingCat.of K)) [IsReduced D] [IsProper rho]
    (hDim : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1)
    (hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
      ∀ [hPrime : (rho x).asIdeal.IsPrime]
        [A : Algebra K (D.presheaf.stalk x)],
      A = RingHom.toAlgebra ((rho.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of K) (rho x)).inv.hom.comp
          (algebraMap K (Localization.AtPrime (rho x).asIdeal)))) →
      (Nonempty (AlgEquiv K
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x)) (PowerSeries K)) ∨
        Nonempty (AlgEquiv K
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x))
          (MvPowerSeries (Fin 2) K ⧸ Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
              Set (MvPowerSeries (Fin 2) K)))))) :
    Finite («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho) := by
  haveI : Finite (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho => (q.1 : D))) :=
    (finite_normalization_geometry K D rho hDim hCompleted).1
  exact Finite.of_equiv _
    (Equiv.ofInjective (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho => (q.1 : D))
      (fun a b h => Subtype.ext h)).symm

/-- Each ordinary node of such a curve has exactly two normalization branches in the
normalization at the generic points. -/
theorem stabilizationFibre_branches
    (K : Type) [Field K] [IsAlgClosed K] (D : Scheme)
    (rho : D ⟶ Spec (CommRingCat.of K))
    [IsReduced D] [LocallyOfFiniteType rho] [QuasiCompact rho]
    [QuasiCompact (Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint))]
    [QuasiSeparated (Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint))]
    (q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho) :
    Nonempty (Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch»
      (Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint)) q.1) :=
  (two_branches_and_residue_maps K D rho q).2.1

end HodgeAtoms
