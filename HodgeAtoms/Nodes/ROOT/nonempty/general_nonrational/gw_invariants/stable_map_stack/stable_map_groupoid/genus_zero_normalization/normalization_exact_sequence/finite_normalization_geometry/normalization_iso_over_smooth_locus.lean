module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import Hironaka.Algebra.RegularSmooth.SchemeForms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus.child2
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus.generic_point_coproduct_quasi_compact"]
theorem generic_point_coproduct_quasi_compact
    {k : Type*} [Field k] {D : Scheme} (rho : D ⟶ Spec (.of k))
    [IsReduced D] [LocallyOfFiniteType rho] [QuasiCompact rho] :
    QuasiCompact (CategoryTheory.Limits.Sigma.desc fun Z :
      {Z // Z ∈ irreducibleComponents D} =>
        D.fromSpecResidueField (IsIrreducible.genericPoint Z.property.1)) := by
  let I := irreducibleComponents D
  have hNoeth : IsNoetherian D := {
    __ := LocallyOfFiniteType.isLocallyNoetherian rho
    __ := QuasiCompact.compactSpace_of_compactSpace rho }
  have hI : Finite I :=
    (@finite_irreducibleComponents_of_isNoetherian D hNoeth).to_subtype
  have hSpecFinite (Z : I) :
      Finite (Spec (CommRingCat.of (D.residueField Z.property.1.genericPoint))) := by
    change Finite (PrimeSpectrum (D.residueField Z.property.1.genericPoint))
    infer_instance
  let X : Scheme := ∐ fun Z : I =>
    Spec (CommRingCat.of (D.residueField Z.property.1.genericPoint))
  let g : X ⟶ D := CategoryTheory.Limits.Sigma.desc fun Z : I =>
    D.fromSpecResidueField (IsIrreducible.genericPoint Z.property.1)
  have hSigma : Finite (Σ Z : I,
      Spec (CommRingCat.of (D.residueField Z.property.1.genericPoint))) :=
    @Finite.instSigma I
      (fun Z => Spec (CommRingCat.of (D.residueField Z.property.1.genericPoint))) hI hSpecFinite
  have hX : Finite X :=
    @Finite.of_equiv X (Σ Z : I,
      Spec (CommRingCat.of (D.residueField Z.property.1.genericPoint))) hSigma
      (AlgebraicGeometry.sigmaMk _).toEquiv
  exact ⟨fun U _ _ =>
    (@Set.toFinite X (g ⁻¹' U)
      (@Finite.of_injective (↑(g ⁻¹' U)) X hX Subtype.val Subtype.val_injective)).isCompact⟩

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus.generic_point_coproduct_quasi_separated"]
theorem generic_point_coproduct_quasi_separated
    {k : Type*} [Field k] {D : Scheme} (rho : D ⟶ Spec (.of k))
    [IsReduced D] [LocallyOfFiniteType rho] [QuasiCompact rho] :
    QuasiSeparated (CategoryTheory.Limits.Sigma.desc fun Z :
      {Z // Z ∈ irreducibleComponents D} =>
        D.fromSpecResidueField (IsIrreducible.genericPoint Z.property.1)) := by
  have hNoeth : IsNoetherian D := {
    __ := LocallyOfFiniteType.isLocallyNoetherian rho
    __ := QuasiCompact.compactSpace_of_compactSpace rho }
  have hI : Finite {Z // Z ∈ irreducibleComponents D} :=
    (@finite_irreducibleComponents_of_isNoetherian D hNoeth).to_subtype
  let Zs : Scheme := ∐ fun Z : {Z // Z ∈ irreducibleComponents D} =>
    Spec (CommRingCat.of (D.residueField (IsIrreducible.genericPoint Z.property.1)))
  have hZs : Finite Zs := (AlgebraicGeometry.sigmaMk _).finite_iff.mp inferInstance
  exact QuasiSeparated.of_quasiSeparatedSpace _

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_iso_over_smooth_locus"]
theorem normalization_iso_over_smooth_locus
    {k : Type*} [Field k] {D : Scheme} (rho : D ⟶ Spec (.of k))
    [IsReduced D] [LocallyOfFiniteType rho] [QuasiCompact rho] :
    CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict
      (@AlgebraicGeometry.Scheme.Hom.fromNormalization _ _
        (CategoryTheory.Limits.Sigma.desc fun Z : {Z // Z ∈ irreducibleComponents D} =>
          D.fromSpecResidueField (IsIrreducible.genericPoint Z.property.1))
        (generic_point_coproduct_quasi_compact rho)
        (generic_point_coproduct_quasi_separated rho))
      rho.smoothLocus) := by
  exact normalization_iso_over_regular_open rho
    (generic_point_coproduct_quasi_compact rho)
    (generic_point_coproduct_quasi_separated rho)
    rho.smoothLocus
    (fun _ hx => AlgebraicGeometry.Scheme.isRegularAt_of_mem_smoothLocus rho hx)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
