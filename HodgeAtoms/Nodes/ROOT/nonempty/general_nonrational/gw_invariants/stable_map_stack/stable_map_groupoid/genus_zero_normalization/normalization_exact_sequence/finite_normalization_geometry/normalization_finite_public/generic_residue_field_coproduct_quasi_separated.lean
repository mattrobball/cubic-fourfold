module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Normalization.Finite
import Mathlib.AlgebraicGeometry.QuasiAffine
import TauCeti.AlgebraicGeometry.ResidueField

public section

universe u

open AlgebraicGeometry




open CategoryTheory Opposite CategoryTheory.Limits







/-- The generic-residue-field coproduct map in the normalization finiteness statement is
quasi-separated under the stated hypotheses on the structure morphism. Its proof uses the finite
set of irreducible components of the Noetherian scheme and the finite coproduct of spectra of
fields. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite.generic_residue_field_coproduct_quasi_separated"]
theorem generic_residue_field_coproduct_quasi_separated
    (k : Type u) [Field k] (D : AlgebraicGeometry.Scheme.{u})
    (rho : D ⟶ AlgebraicGeometry.Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsReduced D]
    [AlgebraicGeometry.LocallyOfFiniteType rho]
    [AlgebraicGeometry.QuasiCompact rho] :
    AlgebraicGeometry.QuasiSeparated
      (CategoryTheory.Limits.Sigma.desc
        (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField (Z.property.1.genericPoint))) := by
  open AlgebraicGeometry CategoryTheory Limits in (
  have : IsNoetherian D := by
    have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian rho
    have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace rho
    exact {}
  have : Finite (irreducibleComponents D) :=
    finite_irreducibleComponents_of_isNoetherian.to_subtype
  let Zs : Scheme.{u} :=
    ∐ fun Z : irreducibleComponents D => Spec (D.residueField Z.property.1.genericPoint)
  have : Finite Zs := (sigmaMk _).finite_iff.mp inferInstance
  exact QuasiSeparated.of_quasiSeparatedSpace _)

