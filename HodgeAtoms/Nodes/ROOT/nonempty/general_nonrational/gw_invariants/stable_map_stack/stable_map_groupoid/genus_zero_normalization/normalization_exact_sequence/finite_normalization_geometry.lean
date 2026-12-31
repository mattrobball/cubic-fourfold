module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_inclusion_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_smooth_relative_dimension_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_surjective
public import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.AlgebraicGeometry.Curves.Family
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry"]
theorem finite_normalization_geometry
    (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u})
    (rho : D ⟶ Spec (CommRingCat.of k))
    [IsReduced D] [IsProper rho]
    (hDim : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1)
    (hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
      ∀ [hPrime : (rho x).asIdeal.IsPrime]
        [A : Algebra k (D.presheaf.stalk x)],
      A = RingHom.toAlgebra ((rho.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) (rho x)).inv.hom.comp
          (algebraMap k (Localization.AtPrime (rho x).asIdeal)))) →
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
    Set.Finite (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => (q.1 : D))) ∧
    IsClosed (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => (q.1 : D))) ∧
    (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => (q.1 : D)))ᶜ =
      (rho.smoothLocus : Set D) ∧
    ∃ (hqc : QuasiCompact (Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint)))
      (hqs : QuasiSeparated (Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint))),
    letI : QuasiCompact (Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint)) := hqc
    letI : QuasiSeparated (Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint)) := hqs
    ∃ (hN : IsNoetherian (Scheme.Hom.normalization (Sigma.desc
        (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint)))),
    letI : IsNoetherian (Scheme.Hom.normalization (Sigma.desc
        (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint))) := hN
    IsFinite (Scheme.Hom.fromNormalization
      (Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint))) ∧
    Function.Surjective (fun x : (Scheme.Hom.normalization
      (Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint))) =>
          Scheme.Hom.fromNormalization (Sigma.desc (fun Z : irreducibleComponents D =>
            D.fromSpecResidueField Z.property.1.genericPoint)) x) ∧
    Set.BijOn (fun Z : Set (Scheme.Hom.normalization
        (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint)) ) =>
      closure (Scheme.Hom.fromNormalization (Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint)) '' Z))
      (irreducibleComponents (Scheme.Hom.normalization
        (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint))))
      (irreducibleComponents D) ∧
    IsIso (morphismRestrict
      (Scheme.Hom.fromNormalization (Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint))) rho.smoothLocus) ∧
    (∀ (Z : Set (Scheme.Hom.normalization
        (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint))))
      (hZ : Z ∈ irreducibleComponents (Scheme.Hom.normalization
        (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint)))),
      IsOpenImmersion ((Scheme.Hom.normalization
        (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint))).irreducibleComponentι Z hZ)) ∧
    (∀ (Z : Set (Scheme.Hom.normalization
        (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint))))
      (hZ : Z ∈ irreducibleComponents (Scheme.Hom.normalization
        (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint)))),
      SmoothOfRelativeDimension 1
        ((Scheme.Hom.normalization
          (Sigma.desc (fun Z : irreducibleComponents D =>
            D.fromSpecResidueField Z.property.1.genericPoint))).irreducibleComponentι Z hZ ≫
          Scheme.Hom.fromNormalization (Sigma.desc (fun Z : irreducibleComponents D =>
            D.fromSpecResidueField Z.property.1.genericPoint)) ≫ rho)) ∧
    (∀ (Z : Set (Scheme.Hom.normalization
        (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint))))
      (hZ : Z ∈ irreducibleComponents (Scheme.Hom.normalization
        (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint)))),
      IsProper ((Scheme.Hom.normalization
          (Sigma.desc (fun Z : irreducibleComponents D =>
            D.fromSpecResidueField Z.property.1.genericPoint))).irreducibleComponentι Z hZ ≫
        Scheme.Hom.fromNormalization (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint)) ≫ rho) ∧
      IsIntegral ((Scheme.Hom.normalization
        (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint))).irreducibleComponent Z hZ)) ∧
    (∀ (Z : Set (Scheme.Hom.normalization (Sigma.desc
        (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint))))
      (hZ : Z ∈ irreducibleComponents (Scheme.Hom.normalization (Sigma.desc
        (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint)))),
      IsClosedImmersion ((Scheme.Hom.normalization (Sigma.desc
        (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint))).irreducibleComponentι Z hZ)) ∧
    (∀ (Z₁ Z₂ : Set (Scheme.Hom.normalization (Sigma.desc
        (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint))))
      (hZ₁ : Z₁ ∈ irreducibleComponents (Scheme.Hom.normalization (Sigma.desc
        (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint))))
      (hZ₂ : Z₂ ∈ irreducibleComponents (Scheme.Hom.normalization (Sigma.desc
        (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint)))),
      Z₁ ≠ Z₂ → Disjoint Z₁ Z₂) ∧
    (∀ x : Scheme.Hom.normalization (Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint)),
      ∃! Z : Set (Scheme.Hom.normalization (Sigma.desc
        (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint))),
        Z ∈ irreducibleComponents (Scheme.Hom.normalization (Sigma.desc
          (fun Z : irreducibleComponents D =>
            D.fromSpecResidueField Z.property.1.genericPoint))) ∧ x ∈ Z) ∧
    (∀ x : Scheme.Hom.normalization (Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint)),
      ∃! Y : Set D, Y ∈ irreducibleComponents D ∧
        ∃ Z : Set (Scheme.Hom.normalization (Sigma.desc
          (fun Z : irreducibleComponents D =>
            D.fromSpecResidueField Z.property.1.genericPoint))),
          Z ∈ irreducibleComponents (Scheme.Hom.normalization (Sigma.desc
            (fun Z : irreducibleComponents D =>
              D.fromSpecResidueField Z.property.1.genericPoint))) ∧
          x ∈ Z ∧ Y = closure
            (Scheme.Hom.fromNormalization (Sigma.desc
              (fun Z : irreducibleComponents D =>
                D.fromSpecResidueField Z.property.1.genericPoint)) '' Z)) := by
  have hCompl :
      (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => (q.1 : D)))ᶜ =
        (rho.smoothLocus : Set D) :=
    HodgeAtoms.nodeLocus_complement_eq_smoothLocus k D rho hDim hCompleted
  have hFin :
      Set.Finite (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => (q.1 : D))) :=
    HodgeAtoms.nodeLocus_finite k D rho hDim hCompleted
  have hClosed :
      IsClosed (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => (q.1 : D))) := by
    have hSmoothOpen : IsOpen (rho.smoothLocus : Set D) := by
      simpa [Scheme.Hom.smoothLocus] using rho.isOpen_smoothLocus
    have hEq :
        Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => (q.1 : D)) =
          (rho.smoothLocus : Set D)ᶜ := by
      simpa using congrArg (fun s : Set D => sᶜ) hCompl
    rw [hEq]
    exact hSmoothOpen.isClosed_compl
  refine ⟨hFin, hClosed, hCompl, ?_⟩
  let g := Sigma.desc (fun Z : irreducibleComponents D =>
    D.fromSpecResidueField Z.property.1.genericPoint)
  have hqc : QuasiCompact g :=
    generic_residue_field_coproduct_quasi_compact k D rho
  have hqs : QuasiSeparated g :=
    generic_residue_field_coproduct_quasi_separated k D rho
  refine ⟨hqc, hqs, ?_⟩
  have : QuasiCompact g := hqc
  have : QuasiSeparated g := hqs
  let N := Scheme.Hom.normalization g
  let nu := Scheme.Hom.fromNormalization g
  have hFinite : IsFinite nu :=
    normalization_finite_at_generic_residue_field_coproduct k D rho
  have hN : IsNoetherian N := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (nu ≫ rho)
    __ := QuasiCompact.compactSpace_of_compactSpace (nu ≫ rho) }
  refine ⟨hN, ?_⟩
  have : IsNoetherian N := hN
  have hSurj : Function.Surjective (fun x : N => nu x) :=
    finite_normalization_geometry.normalization_surjective k D rho ‹IsReduced D› inferInstance inferInstance
  have hBij : Set.BijOn (fun Z : Set N => closure (nu '' Z))
      (irreducibleComponents N) (irreducibleComponents D) :=
    normalization_component_bijection k D rho
  have hIso : IsIso (morphismRestrict nu rho.smoothLocus) :=
    finite_normalization_geometry.normalization_iso_over_smooth_locus rho
  have hOpenImm : ∀ (Z : Set N) (hZ : Z ∈ irreducibleComponents N),
      IsOpenImmersion (N.irreducibleComponentι Z hZ) :=
    component_inclusion_open k D rho
  have hSmooth : ∀ (Z : Set N) (hZ : Z ∈ irreducibleComponents N),
      SmoothOfRelativeDimension 1 (N.irreducibleComponentι Z hZ ≫ nu ≫ rho) :=
    normalization_component_smoothOfRelativeDimension_one k D rho hDim
  have hClosedImm : ∀ (Z : Set N) (hZ : Z ∈ irreducibleComponents N),
      IsClosedImmersion (N.irreducibleComponentι Z hZ) := fun Z hZ => inferInstance
  have hProperIntegral : ∀ (Z : Set N) (hZ : Z ∈ irreducibleComponents N),
      IsProper (N.irreducibleComponentι Z hZ ≫ nu ≫ rho) ∧
        IsIntegral (N.irreducibleComponent Z hZ) := by
    have hSrcRed : IsReduced (∐ fun Z : irreducibleComponents D =>
        Spec (D.residueField Z.property.1.genericPoint)) := by
      let fam : irreducibleComponents D → Scheme := fun Z =>
        Spec (D.residueField Z.property.1.genericPoint)
      apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := sigmaOpenCover fam)
      intro i
      rw [show (sigmaOpenCover fam).X i = fam i from rfl]
      exact (affine_isReduced_iff _).2 inferInstance
    have : IsReduced N := inferInstance
    intro Z hZ
    have : IsOpenImmersion (N.irreducibleComponentι Z hZ) := hOpenImm Z hZ
    have : IsReduced (N.irreducibleComponent Z hZ) :=
      isReduced_of_isOpenImmersion (N.irreducibleComponentι Z hZ)
    exact ⟨inferInstance, isIntegral_of_irreducibleSpace_of_isReduced (N.irreducibleComponent Z hZ)⟩
  have hDisj : ∀ (Z₁ Z₂ : Set N) (hZ₁ : Z₁ ∈ irreducibleComponents N)
      (hZ₂ : Z₂ ∈ irreducibleComponents N), Z₁ ≠ Z₂ → Disjoint Z₁ Z₂ := by
    intro Z₁ Z₂ hZ₁ hZ₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    have : IsOpenImmersion (N.irreducibleComponentι Z₁ hZ₁) := hOpenImm Z₁ hZ₁
    have hRange₁ : Set.range (N.irreducibleComponentι Z₁ hZ₁) = Z₁ := by
      rw [Scheme.irreducibleComponentι]
      exact (Scheme.IdealSheafData.range_subschemeι
        (I := N.irreducibleComponentIdeal Z₁ hZ₁)).trans rfl
    have hZ₁open : IsOpen Z₁ := by
      rw [← hRange₁]
      exact (N.irreducibleComponentι Z₁ hZ₁).isOpenEmbedding.isOpen_range
    have hZ₁closed : IsClosed Z₁ := isClosed_of_mem_irreducibleComponents Z₁ hZ₁
    have hZ₂closed : IsClosed Z₂ := isClosed_of_mem_irreducibleComponents Z₂ hZ₂
    let η₂ := hZ₂.1.genericPoint
    have hη₂gen : IsGenericPoint η₂ Z₂ := hZ₂.1.isGenericPoint_genericPoint hZ₂closed
    have hspec : η₂ ⤳ x := hη₂gen.specializes hx₂
    have hη₂mem : η₂ ∈ Z₁ := hspec.mem_open hZ₁open hx₁
    have hsub : Z₂ ⊆ Z₁ := by
      rw [← hη₂gen.def]
      exact hZ₁closed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη₂mem)
    exact (le_antisymm (hZ₂.2 hZ₁.1 hsub) hsub)
  have hUniqZ : ∀ x : N, ∃! Z : Set N, Z ∈ irreducibleComponents N ∧ x ∈ Z := by
    intro x
    obtain ⟨Z, hZ, hsub⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible {x} isIrreducible_singleton
    have hxZ : x ∈ Z := hsub (Set.mem_singleton x)
    refine ⟨Z, ⟨hZ, hxZ⟩, ?_⟩
    rintro Z' ⟨hZ', hxZ'⟩
    by_contra hne
    exact Set.disjoint_left.mp (hDisj Z' Z hZ' hZ hne) hxZ' hxZ
  have hUniqY : ∀ x : N, ∃! Y : Set D, Y ∈ irreducibleComponents D ∧
      ∃ Z : Set N, Z ∈ irreducibleComponents N ∧ x ∈ Z ∧ Y = closure (nu '' Z) := by
    intro x
    obtain ⟨Z, ⟨hZ, hxZ⟩, hZuniq⟩ := hUniqZ x
    refine ⟨closure (nu '' Z), ⟨hBij.mapsTo hZ, Z, hZ, hxZ, rfl⟩, ?_⟩
    rintro Y ⟨_, Z', hZ', hxZ', rfl⟩
    rw [hZuniq Z' ⟨hZ', hxZ'⟩]
  exact ⟨hFinite, hSurj, hBij, hIso, hOpenImm, hSmooth, hProperIntegral, hClosedImm,
    hDisj, hUniqZ, hUniqY⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence
