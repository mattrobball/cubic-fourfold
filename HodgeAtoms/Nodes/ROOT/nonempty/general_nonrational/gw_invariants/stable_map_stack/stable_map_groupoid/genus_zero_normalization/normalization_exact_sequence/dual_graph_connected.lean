module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph_connected_finite_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph_connected_path_connected

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms

noncomputable section

/-- For a nonempty connected proper reduced one-dimensional scheme over an algebraically
closed field, with smooth-point or ordinary-node completed local rings, its actual dual
incidence graph has finite vertex and edge sets, a nonempty vertex type, and is connected.
The graph is the native Mathlib graph built from the irreducible components and the actual
normalization branches at the ordinary nodes, so loops, repeated edges, and the node-free case
retain their prescribed meaning. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph_connected"]
theorem dualGraphConnected
    (k : Type) [Field k] [IsAlgClosed k] (D : Scheme)
    (rho : D ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    [IsReduced D] [IsProper rho]
    (hNonempty : Nonempty D)
    (hConnected : _root_.IsConnected (Set.univ : Set D))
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
              Set (MvPowerSeries (Fin 2) k)))))) :
    let G := dualGraph k D rho hDim hCompleted
    Set.Finite (Set.univ : Set (irreducibleComponents D)) ∧
      Set.Finite (Set.univ : Set («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho)) ∧
      Nonempty (irreducibleComponents D) ∧
      ∀ v w : irreducibleComponents D, Relation.ReflTransGen G.Adj v w := by
  have hCompleted' : ∀ (x : D), IsClosed ({x} : Set D) →
      letI : Algebra k (D.presheaf.stalk x) :=
        AlgebraicGeometry.Scheme.Hom.stalkAlgebra rho x
      (Nonempty (AlgEquiv k
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x)) (PowerSeries k)) ∨
        Nonempty (AlgEquiv k
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x))
          (MvPowerSeries (Fin 2) k ⧸ Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
              Set (MvPowerSeries (Fin 2) k))))) := fun x hx => by
    let : (rho x).asIdeal.IsPrime := (rho x).isPrime
    let : Algebra k (D.presheaf.stalk x) :=
      AlgebraicGeometry.Scheme.Hom.stalkAlgebra rho x
    refine hCompleted x hx ?_
    apply Algebra.algebra_ext
    intro r
    rw [AlgebraicGeometry.Scheme.Hom.algebraMap_stalkAlgebra]
    have hcomp :
        CommRingCat.ofHom (algebraMap k (Localization.AtPrime (rho x).asIdeal)) ≫
          (Spec.stalkIso (CommRingCat.of k) (rho x)).inv ≫ rho.stalkMap x =
        (Scheme.ΓSpecIso (.of k)).inv ≫ rho.app ⊤ ≫
          D.presheaf.germ (rho ⁻¹ᵁ ⊤) x trivial :=
      (Spec.algebraMap_stalkIso_inv_assoc (R := CommRingCat.of k) (rho x)
        (rho.stalkMap x)).trans
        (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·)
          (Scheme.Hom.germ_stalkMap rho ⊤ x trivial))
    exact (congrArg (fun f => f.hom r) hcomp).symm
  have hData := dualGraphConnected_finiteData k D rho hNonempty hDim hCompleted'
  have hPaths := dualGraphConnected_pathConnected k D rho hNonempty hConnected
    (TauCeti.isPureDimensional_iff.mpr (fun Z hZ => by
      simpa using hDim Z hZ))
    (fun x hx => by
      let : (rho x).asIdeal.IsPrime := (rho x).isPrime
      let : Algebra k (D.presheaf.stalk x) :=
        AlgebraicGeometry.Scheme.Hom.stalkAlgebra rho x
      refine hCompleted x hx ?_
      apply Algebra.algebra_ext
      intro r
      rw [AlgebraicGeometry.Scheme.Hom.algebraMap_stalkAlgebra]
      have hcomp :
          CommRingCat.ofHom (algebraMap k (Localization.AtPrime (rho x).asIdeal)) ≫
            (Spec.stalkIso (CommRingCat.of k) (rho x)).inv ≫ rho.stalkMap x =
          (Scheme.ΓSpecIso (.of k)).inv ≫ rho.app ⊤ ≫
            D.presheaf.germ (rho ⁻¹ᵁ ⊤) x trivial :=
        (Spec.algebraMap_stalkIso_inv_assoc (R := CommRingCat.of k) (rho x)
          (rho.stalkMap x)).trans
          (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·)
            (Scheme.Hom.germ_stalkMap rho ⊤ x trivial))
      exact (congrArg (fun f => f.hom r) hcomp).symm)
  exact ⟨hData.1, hData.2.1, hData.2.2, hPaths⟩

end

end HodgeAtoms
