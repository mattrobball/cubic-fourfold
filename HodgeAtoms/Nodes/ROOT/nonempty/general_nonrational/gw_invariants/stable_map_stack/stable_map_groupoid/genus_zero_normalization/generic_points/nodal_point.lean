module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.RingTheory.Node.Completed
public import TauCeti.Topology.PureDimension
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.PowerSeries.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.base_ring_to_stalk

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Passing from the quotient by `XY` to the completed node at zero preserves the existence
of a scalar-preserving ring equivalence from any fixed source. -/
theorem nonempty_algEquiv_completedNodeAlgebra_zero_iff {K A : Type*}
    [CommRing K] [Ring A] (scalar : SMul K A) :
    letI := scalar
    Nonempty (A ≃ₐ[K] TauCeti.CompletedNodeAlgebra K 0) ↔
      Nonempty (A ≃ₐ[K] (MvPowerSeries (Fin 2) K ⧸
        Ideal.span {MvPowerSeries.X (σ := Fin 2) (R := K) 0 * MvPowerSeries.X 1})) := by
  let := scalar
  let e : (MvPowerSeries (Fin 2) K ⧸
      Ideal.span {MvPowerSeries.X (σ := Fin 2) (R := K) 0 * MvPowerSeries.X 1})
      ≃ₐ[K] TauCeti.CompletedNodeAlgebra K 0 :=
    Ideal.quotientEquivAlgOfEq K (by simp)
  exact ⟨fun ⟨f⟩ => ⟨f.trans e.symm⟩, fun ⟨f⟩ => ⟨f.trans e⟩⟩

/-- At a closed point of a locally finite type, pure one-dimensional scheme over an algebraically
closed field, the two alternatives for the completed local ring may be read with the base algebra
of the stalk and with membership in the ordinary-node locus. -/
@[blueprint "nodal_point_alternatives_iff"]
theorem nodalPoint_alternatives_iff (K : Type) [Field K] [IsAlgClosed K] (D : Scheme.{0})
    [D.Over (Spec (CommRingCat.of K))]
    [AlgebraicGeometry.LocallyOfFiniteType (D ↘ Spec (CommRingCat.of K))]
    (_hD : TauCeti.IsPureDimensional 1 D) (q : D) (hq : IsClosed ({q} : Set D)) :
    (Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk q))
        (D.presheaf.stalk q) ≃ₐ[K] PowerSeries K) ∨
      q ∈ Set.range (fun p : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D (D ↘ Spec (CommRingCat.of K)) => p.1)) ↔
    (
      let R := D.presheaf.stalk q
      letI : ((D ↘ Spec (CommRingCat.of K)) q).asIdeal.IsPrime :=
        ((D ↘ Spec (CommRingCat.of K)) q).isPrime
      letI : Algebra K R :=
        RingHom.toAlgebra (((D ↘ Spec (CommRingCat.of K)).stalkMap q).hom.comp
          ((Spec.stalkIso (CommRingCat.of K)
              ((D ↘ Spec (CommRingCat.of K)) q)).inv.hom.comp
            (algebraMap K (Localization.AtPrime
              ((D ↘ Spec (CommRingCat.of K)) q).asIdeal))))
      let C := AdicCompletion (IsLocalRing.maximalIdeal R) R
      Nonempty (AlgEquiv K C (PowerSeries K)) ∨
        Nonempty (AlgEquiv K C (TauCeti.CompletedNodeAlgebra K 0))) := by
  dsimp only
  refine or_congr ?_ ?_
  · rw [stalkMap_comp_stalkIso_inv_comp_algebraMap K D q]
  · rw [nonempty_algEquiv_completedNodeAlgebra_zero_iff]
    refine ⟨?_, fun h => ⟨⟨q, hq, h⟩, rfl⟩⟩
    rintro ⟨p, rfl⟩
    exact p.2.2

end HodgeAtoms
