module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.native_proj_geometry_facts
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
public import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# Projectivity of the normalization components of a genus-zero marked map over an algebraically
closed field

Let `C` be the source curve of a genus-zero `n`-marked map over `Spec K`, `K` an algebraically
closed field, `g` the morphism from the disjoint union of the residue-field spectra at the
generic points of its irreducible components, and `N` the relative normalization of `C` in `g`
with `ν : N ⟶ C` the normalization morphism. Every irreducible component of `N`, with its
reduced closed subscheme structure, has its composite to `Spec K` projective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

namespace Stack

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every irreducible component of the normalization of the source curve of a genus-zero
`n`-marked map over `Spec K` (`K` an algebraically closed field) is projective over `Spec K`. -/
@[blueprint "def.stack_layer.users.concepts.marked_map_fibre_normalization_components_projective"]
lemma markedMapFibreNormalizationComponentsProjective
    (K : Type u) [Field K] [IsAlgClosed K]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of K)) (n : ℕ)
    (ξ : MarkedMapObject sY (𝟙 (Spec (.of K))) n) :
    let C := ξ.of.obj.curve.total
    let π := ξ.of.obj.curve.toBase
    letI : AlgebraicGeometry.IsReduced C := ξ.of.obj.curve.prestableFamily.atWorstNodalOfRelativeDimensionOne.isReduced
    let g := Limits.Sigma.desc
      (fun Z : irreducibleComponents C => C.fromSpecResidueField Z.property.1.genericPoint)
    letI : QuasiCompact g := generic_residue_field_coproduct_quasi_compact K C π
    letI : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated K C π
    let N := Scheme.Hom.normalization g
    let ν := Scheme.Hom.fromNormalization g
    letI : IsFinite ν := normalization_finite_at_generic_residue_field_coproduct K C π
    letI : AlgebraicGeometry.IsNoetherian N := {
      __ := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ π)
      __ := QuasiCompact.compactSpace_of_compactSpace (ν ≫ π) }
    ∀ (Z : irreducibleComponents N),
      let C_Z : Over (Spec (.of K)) := Over.mk ((N.irreducibleComponentι Z.1 Z.2 ≫ ν) ≫ π)
      IsProjective C_Z.hom := by
  classical
  intro C π g N ν Z
  have : AlgebraicGeometry.IsReduced C :=
    ξ.of.obj.curve.prestableFamily.atWorstNodalOfRelativeDimensionOne.isReduced
  have : QuasiCompact g := generic_residue_field_coproduct_quasi_compact K C π
  have : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated K C π
  have : IsFinite ν := normalization_finite_at_generic_residue_field_coproduct K C π
  have : AlgebraicGeometry.IsNoetherian N := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ π)
    __ := QuasiCompact.compactSpace_of_compactSpace (ν ≫ π) }
  haveI : TauCeti.AlgebraicGeometry.PrestableFamily π := ξ.of.obj.curve.prestableFamily
  have : AlgebraicGeometry.IsNoetherian C := {
    __ := LocallyOfFiniteType.isLocallyNoetherian π
    __ := QuasiCompact.compactSpace_of_compactSpace π }
  let i := N.irreducibleComponentι Z.1 Z.2
  have hdimC : topologicalKrullDim C ≤ 1 :=
    ((TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field π).mp inferInstance).2
  have hdimN : topologicalKrullDim N ≤ 1 := by
    have hle :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE
        (d := 0) ν
    exact hle.trans (by simpa using hdimC)
  have hdimZ : topologicalKrullDim (N.irreducibleComponent Z.1 Z.2) ≤ 1 := by
    exact (topologicalKrullDim_subspace_le N Z.1).trans hdimN
  have hproperZ : IsProper (i ≫ ν ≫ π) := by
    infer_instance
  change IsProjective (i ≫ ν ≫ π)
  letI : IsProper (i ≫ ν ≫ π) := hproperZ
  obtain ⟨n, j, hj, hcomp⟩ :=
    HodgeAtoms.proper_curve_h_projective K (N.irreducibleComponent Z.1 Z.2)
      (i ≫ ν ≫ π) hdimZ
  have hP :=
    Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.native_proj_projective
      K n
  obtain ⟨P⟩ := hP.nonempty_presentation
  have hmap :
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) ≫
          (Scheme.Spec.mapIso
            (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) K).toCommRingCatIso.op).symm.hom =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K 0))) := by
    congr 1
  have := P.isClosedImmersion
  refine ⟨⟨@ProjectiveSpace.Presentation.mk _ _ _ P.ambientDimension (j ≫ P.immersion)
    inferInstance ?_⟩⟩
  have h2 := P.immersion_toBase.trans hmap
  rw [Category.assoc]
  erw [h2]
  exact hcomp

end Stack

end HodgeAtoms
