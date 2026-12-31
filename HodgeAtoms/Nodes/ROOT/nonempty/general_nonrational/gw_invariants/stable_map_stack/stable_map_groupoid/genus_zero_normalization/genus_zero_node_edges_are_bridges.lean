module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.genus_zero_node_edges_cardinality_bridges
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.genus_zero_node_edge_count_eq_components_sub_one
public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph_connected
public import Hironaka.AnalyticSpace.KSpace
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open Module (finrank)
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

noncomputable section

/-- For every algebraically closed field K with a specified algebra structure over C and every
nonempty connected proper reduced K-scheme D of pure dimension one, suppose that every closed
point has the smooth-point or ordinary-node completed-local K-algebra condition used by
`prestableFamily_geometricFiber_nodal`. Form the actual dual graph whose vertices are the irreducible
components of D and whose edges are the actual ordinary nodes, attached by their normalization
branches; this is the native Mathlib graph, retaining loops and distinct edges with equal
endpoints. If the arithmetic genus is zero, every edge is a bridge: its singleton is an edge
cut, equivalently there is a set S of component vertices with `Graph.edgeCut G S = {e}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.genus_zero_node_edges_are_bridges"]
theorem genusZeroNodeEdgesAreBridges
    (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (D : Scheme.{0}) [D.Over (Spec (CommRingCat.of K))]
    [IsProper (D ↘ Spec (CommRingCat.of K))]
    [ConnectedSpace D] [Nonempty D] [IsReduced D]
    (hD : TauCeti.IsPureDimensional 1 D)
    (hnodal : ∀ q : D, IsClosed ({q} : Set D) →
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
        Nonempty
          (AlgEquiv K C
            (MvPowerSeries (Fin 2) K ⧸
              Ideal.span
                ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
                  MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
                  Set (MvPowerSeries (Fin 2) K))))) :
    let ρ : D ⟶ Spec (CommRingCat.of K) := D ↘ Spec (CommRingCat.of K)
    let hDim : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1 := by
        intro Z hZ
        change topologicalKrullDim Z = 1
        exact (TauCeti.isPureDimensional_iff.mp hD) Z hZ
    let hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
        ∀ [_hPrime : (ρ x).asIdeal.IsPrime]
          [A : Algebra K (D.presheaf.stalk x)],
        A = RingHom.toAlgebra ((ρ.stalkMap x).hom.comp
          ((Spec.stalkIso (CommRingCat.of K) (ρ x)).inv.hom.comp
            (algebraMap K (Localization.AtPrime (ρ x).asIdeal)))) →
        (Nonempty (AlgEquiv K
            (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
              (D.presheaf.stalk x)) (PowerSeries K)) ∨
          Nonempty
            (AlgEquiv K
              (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
                (D.presheaf.stalk x))
              (MvPowerSeries (Fin 2) K ⧸
                Ideal.span
                  ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
                    MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
                    Set (MvPowerSeries (Fin 2) K))))) := by
      intro x hx _ A hA
      subst hA
      exact hnodal x hx
    let G := dualGraph K D ρ hDim hCompleted
    arithmeticGenus K D (pure_dimension_one_bound D hD) = 0 →
      ∀ e ∈ G.edgeSet, Graph.IsBridge G e := by
  letI : CharZero K :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℂ K))
  intro ρ hDim hCompleted G hGen
  have hdual := dualGraphConnected K D ρ (by infer_instance)
    (by exact ⟨Set.univ_nonempty, isPreconnected_univ⟩) hDim hCompleted
  letI : Finite (irreducibleComponents D) := Finite.of_finite_univ hdual.1
  letI : Finite
      («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D ρ) :=
    Finite.of_finite_univ hdual.2.1
  have hconn : ∀ v ∈ G.vertexSet, ∀ w ∈ G.vertexSet, Relation.ReflTransGen G.Adj v w :=
    fun v _ w _ => hdual.2.2.2 v w
  have hcard : Nat.card G.edgeSet + 1 = Nat.card G.vertexSet := by
    simpa only [G] using
      genusZeroNodeEdgeCountEqComponentsSubOne K D hD hDim hCompleted hGen
  exact genusZeroNodeEdgesCardinalityBridges G hconn hcard

end

end HodgeAtoms
