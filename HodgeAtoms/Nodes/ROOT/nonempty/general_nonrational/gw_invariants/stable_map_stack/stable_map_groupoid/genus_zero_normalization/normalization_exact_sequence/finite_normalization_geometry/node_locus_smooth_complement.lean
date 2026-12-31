module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import Hironaka.Algebra.Local.CohenIso
public import Hironaka.Algebra.RegularSmooth.RegularSmoothEquiv
public import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.regularity_from_completed_curve_local_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.curve_singular_locus_closed_point_detection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.ordinary_node_completion_nonsmooth
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

@[expose] public section

open AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

/-- Regularity of the actual completed stalk implies smoothness at the point.
This uses preservation of dimension and of the maximal ideal's generator count;
it does not assume a completed local model or restrict to closed points. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.completion_regular_smooth_closed_point"]
theorem mem_smoothLocus_of_regular_completedStalk
    (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u})
    (ρ : D ⟶ Spec (.of k)) [LocallyOfFiniteType ρ] (x : D)
    (hRegular : IsRegularLocalRing
      (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
        (D.presheaf.stalk x))) :
    x ∈ ρ.smoothLocus := by
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
  let R := D.presheaf.stalk x
  let : IsRegularLocalRing
      (AdicCompletion (IsLocalRing.maximalIdeal R) R) := hRegular
  apply (Scheme.mem_smoothLocus_iff_isRegularAt ρ x).mpr
  change IsRegularLocalRing R
  apply (isRegularLocalRing_iff R).mpr
  have h := (isRegularLocalRing_iff
    (AdicCompletion (IsLocalRing.maximalIdeal R) R)).mp hRegular
  rwa [AdicCompletion.spanFinrank_maximalIdeal_eq,
    IsLocalRing.ringKrullDim_adicCompletion_eq] at h

/-- For a reduced pure one-dimensional scheme over an algebraically closed field whose closed
points have exactly the smooth-point or ordinary-node completed local models, the complement of
the image of the ordinary-node locus is the scheme morphism's smooth locus. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement"]
theorem nodeLocus_complement_eq_smoothLocus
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
    (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D ρ => (q.1 : D)))ᶜ =
      (ρ.smoothLocus : Set D) := by
  classical
  ext x
  change x ∉ Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D ρ => (q.1 : D)) ↔
    x ∈ ρ.smoothLocus
  constructor
  · intro hx
    have hpoint :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.curve_singular_locus_closed_point_detection
        k D ρ hDim x
    rcases hpoint with hclosed | ⟨Z, rfl, hgenericSmooth⟩
    · let : (ρ x).asIdeal.IsPrime := (ρ x).isPrime
      let : Algebra k (D.presheaf.stalk x) :=
        RingHom.toAlgebra ((ρ.stalkMap x).hom.comp
          ((Spec.stalkIso (CommRingCat.of k) (ρ x)).inv.hom.comp
            (algebraMap k (Localization.AtPrime (ρ x).asIdeal))))
      rcases hCompleted x hclosed rfl with hpower | hnode
      · exact HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.regularity_from_completed_curve_local_model
          D ρ hclosed hpower
      · exact False.elim (hx ⟨⟨x, hclosed, hnode⟩, rfl⟩)
    · exact hgenericSmooth
  · intro hsmooth hrange
    rcases hrange with ⟨q, rfl⟩
    rcases q with ⟨x, hclosed, hnode⟩
    let : (ρ x).asIdeal.IsPrime := (ρ x).isPrime
    let : Algebra k (D.presheaf.stalk x) :=
      RingHom.toAlgebra ((ρ.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) (ρ x)).inv.hom.comp
          (algebraMap k (Localization.AtPrime (ρ x).asIdeal))))
    exact (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.ordinaryNodeCompletionNonsmooth
      k D ρ ‹LocallyOfFiniteType ρ› ‹QuasiCompact ρ› ‹IsReduced D› x hclosed hnode) hsmooth

end HodgeAtoms
