module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement
public import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus
import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

open AlgebraicGeometry Opposite

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_finite"]
theorem nodeLocus_finite
    (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u})
    (ρ : D ⟶ Spec (.of k))
    [LocallyOfFiniteType ρ] [QuasiCompact ρ] [IsReduced D]
    (hDim : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1)
    (hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
      ∀ [_hPrime : (ρ x).asIdeal.IsPrime]
        [A : Algebra k (D.presheaf.stalk x)],
      A = RingHom.toAlgebra ((ρ.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) (ρ x)).inv.hom.comp
          (algebraMap k (Localization.AtPrime (ρ x).asIdeal)))) →
      (Nonempty
          (AlgEquiv k
            (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
              (D.presheaf.stalk x))
            (PowerSeries k)) ∨
        Nonempty
          (AlgEquiv k
            (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
              (D.presheaf.stalk x))
            (MvPowerSeries (Fin 2) k ⧸
              Ideal.span
                ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 *
                  MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
                  Set (MvPowerSeries (Fin 2) k)))))) :
    Set.Finite (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D ρ => (q.1 : D))) := by
  let nodes : Set D := Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D ρ => (q.1 : D))
  have hNoeth : TopologicalSpace.NoetherianSpace D := by
    let : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
    let : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
    let : IsNoetherian D := ⟨⟩
    infer_instance
  have hComplement := nodeLocus_complement_eq_smoothLocus
    k D ρ hDim hCompleted
  have hNodesClosed : IsClosed nodes := by
    have hSmoothOpen : IsOpen (ρ.smoothLocus : Set D) := by
      simpa [Scheme.Hom.smoothLocus] using ρ.isOpen_smoothLocus
    have hNodesEq : nodes = (ρ.smoothLocus : Set D)ᶜ := by
      simpa using congrArg (fun s : Set D => sᶜ) hComplement
    rw [hNodesEq]
    exact hSmoothOpen.isClosed_compl
  have hEachNodeClosed : ∀ x ∈ nodes, IsClosed ({x} : Set D) := by
    rintro x ⟨q, rfl⟩
    exact q.2.1
  obtain ⟨components, hComponentsFinite, hComponentsClosed,
      hComponentsIrreducible, hNodesEq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hNodesClosed
  have hComponentFinite : ∀ t ∈ components, t.Finite := by
    intro t ht
    let η := (hComponentsIrreducible t ht).genericPoint
    have hηGeneric : IsGenericPoint η t :=
      (hComponentsIrreducible t ht).isGenericPoint_genericPoint (hComponentsClosed t ht)
    have hηNodes : η ∈ nodes := by
      rw [hNodesEq]
      exact Set.mem_sUnion.mpr ⟨t, ht, hηGeneric.mem⟩
    have hηClosed := hEachNodeClosed η hηNodes
    have htSingleton : t = ({η} : Set D) := by
      rw [← hηGeneric.def]
      exact hηClosed.closure_eq
    rw [htSingleton]
    exact Set.finite_singleton η
  have hNodesFinite : nodes.Finite := by
    rw [hNodesEq]
    simpa [Set.sUnion_eq_biUnion] using
      hComponentsFinite.biUnion hComponentFinite
  simpa [nodes] using hNodesFinite

end HodgeAtoms
