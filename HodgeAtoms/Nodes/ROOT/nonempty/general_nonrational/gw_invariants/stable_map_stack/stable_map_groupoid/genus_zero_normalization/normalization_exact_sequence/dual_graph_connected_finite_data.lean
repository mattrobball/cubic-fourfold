module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph
public import Hironaka.Algebra.RegularSmooth.Stalk

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms

noncomputable section

@[blueprint "dual_graph_connected_finite_data"]
theorem dualGraphConnected_finiteData
    (k : Type) [Field k] [IsAlgClosed k] (D : Scheme)
    (rho : D ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    [IsReduced D] [IsProper rho]
    (hNonempty : Nonempty D)
    (hDim : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1)
    (hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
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
              Set (MvPowerSeries (Fin 2) k)))))) :
    let G := dualGraph k D rho hDim
      (fun x hx _ A hA => by
        have hAlg : A = AlgebraicGeometry.Scheme.Hom.stalkAlgebra rho x := by
          rw [hA]
          apply Algebra.algebra_ext
          intro r
          change ((rho.stalkMap x).hom.comp
            ((Spec.stalkIso (CommRingCat.of k) (rho x)).inv.hom.comp
              (algebraMap k (Localization.AtPrime (rho x).asIdeal)))) r =
            (@algebraMap k (D.presheaf.stalk x) _ _
              (AlgebraicGeometry.Scheme.Hom.stalkAlgebra rho x)) r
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
          exact congrArg (fun f => f.hom r) hcomp
        subst hAlg
        exact hCompleted x hx)
    G.vertexSet.Finite ∧ G.edgeSet.Finite ∧
      Nonempty (irreducibleComponents D) := by
  intro G
  have : IsLocallyNoetherian (Scheme.Spec.obj (op (CommRingCat.of k))) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of k)))
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian rho
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace rho
  have : IsNoetherian D := {}
  have : Finite (irreducibleComponents D) := finite_irreducibleComponents_of_isNoetherian
  have hCompleted' : ∀ (x : D), IsClosed ({x} : Set D) →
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
              Set (MvPowerSeries (Fin 2) k))))) := by
    intro x hx _ A hA
    have hAlg : A = AlgebraicGeometry.Scheme.Hom.stalkAlgebra rho x := by
      rw [hA]
      apply Algebra.algebra_ext
      intro r
      change ((rho.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) (rho x)).inv.hom.comp
          (algebraMap k (Localization.AtPrime (rho x).asIdeal)))) r =
        (@algebraMap k (D.presheaf.stalk x) _ _
          (AlgebraicGeometry.Scheme.Hom.stalkAlgebra rho x)) r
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
      exact congrArg (fun f => f.hom r) hcomp
    subst hAlg
    exact hCompleted x hx
  have hQfin : Set.Finite (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => (q.1 : D))) :=
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
      k D rho hDim hCompleted').1
  have : Finite («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho) :=
    @Finite.of_injective_finite_range _ _ (fun q => (q.1 : D)) (fun _ _ h => Subtype.ext h) hQfin.to_subtype
  refine ⟨Set.toFinite G.vertexSet, Set.toFinite G.edgeSet, ?_⟩
  obtain ⟨x⟩ := hNonempty
  obtain ⟨Z, hZ, _⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible {x} isIrreducible_singleton
  exact ⟨⟨Z, hZ⟩⟩

end

end HodgeAtoms
