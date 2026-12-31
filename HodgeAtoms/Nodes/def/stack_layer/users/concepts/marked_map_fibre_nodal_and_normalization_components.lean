module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_smooth_relative_dimension_one
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_fibre_projective
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_fibre_normalization_components_projective
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# The curve of a genus-zero marked map over an algebraically closed field

The source curve `C` of a genus-zero marked map over `Spec K`, `K` an algebraically closed field,
is projective, connected, reduced and of genus zero, and the normalization of `C` in the coproduct
of the spectra of the residue fields at the generic points of its irreducible components has
irreducible components that are smooth of relative dimension one, projective and connected over
`Spec K`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

namespace Stack

universe u

/-- The curve `C` of a genus-zero `n`-marked map over `Spec K` (`K` an algebraically closed field)
to a scheme `Y` over `Spec K` is projective, connected and reduced over `Spec K`, has genus zero,
and the morphism `g : ∐_Z Spec κ(η_Z) ⟶ C` from the generic points of its irreducible components is
quasi-compact and quasi-separated; the normalization `N` of `C` in `g` is noetherian, and every
irreducible component of `N` is smooth of relative dimension `1`, projective and connected over
`Spec K`. -/
@[blueprint "def.stack_layer.users.concepts.marked_map_fibre_nodal_and_normalization_components"]
lemma markedMapFibreNodalAndNormalizationComponents
    (K : Type u) [Field K] [IsAlgClosed K]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of K)) (n : ℕ)
    (ξ : MarkedMapObject sY (𝟙 (Spec (.of K))) n) :
    let C : Over (Spec (.of K)) := Over.mk ξ.of.obj.curve.toBase
    let g : (∐ fun (Z : irreducibleComponents C.left) =>
        Spec (C.left.residueField Z.property.1.genericPoint)) ⟶ C.left :=
      Limits.Sigma.desc (fun Z => C.left.fromSpecResidueField Z.property.1.genericPoint)
    IsProjective C.hom ∧ ConnectedSpace C.left ∧ AlgebraicGeometry.IsReduced C.left ∧
      GenusZero ξ.of.obj.curve.toBase ∧
      QuasiCompact g ∧ QuasiSeparated g ∧
      (∀ (hqc : QuasiCompact g) (hqs : QuasiSeparated g),
        letI : QuasiCompact g := hqc
        letI : QuasiSeparated g := hqs
        AlgebraicGeometry.IsNoetherian (Scheme.Hom.normalization g)) ∧
      (∀ (hqc : QuasiCompact g) (hqs : QuasiSeparated g),
        letI : QuasiCompact g := hqc
        letI : QuasiSeparated g := hqs
        let N := Scheme.Hom.normalization g
        let ν : N ⟶ C.left := Scheme.Hom.fromNormalization g
        ∀ (hNoeth : AlgebraicGeometry.IsNoetherian N),
          letI : AlgebraicGeometry.IsNoetherian N := hNoeth
          ∀ (Z : irreducibleComponents N),
            let C_Z : Over (Spec (.of K)) :=
              Over.mk ((N.irreducibleComponentι Z.1 Z.2 ≫ ν) ≫ ξ.of.obj.curve.toBase)
            SmoothOfRelativeDimension 1 C_Z.hom ∧ IsProjective C_Z.hom ∧
              ConnectedSpace C_Z.left) := by
  have hPrest : TauCeti.AlgebraicGeometry.PrestableFamily ξ.of.obj.curve.toBase := inferInstance
  have hgenus : GenusZero ξ.of.obj.curve.toBase := ξ.of.property
  have hconn : ConnectedSpace ξ.of.obj.curve.total :=
    GeometricallyConnected.connectedSpace_of_subsingleton ξ.of.obj.curve.toBase
  have hred : AlgebraicGeometry.IsReduced ξ.of.obj.curve.total := by
    have hnod : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
        ξ.of.obj.curve.toBase :=
      hPrest.atWorstNodalOfRelativeDimensionOne
    exact TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.isReduced hnod
  have hLFT : LocallyOfFiniteType ξ.of.obj.curve.toBase := inferInstance
  have hQC : QuasiCompact ξ.of.obj.curve.toBase := inferInstance
  have hqc : QuasiCompact (Limits.Sigma.desc
      (fun Z : irreducibleComponents ξ.of.obj.curve.total =>
        ξ.of.obj.curve.total.fromSpecResidueField Z.property.1.genericPoint)) :=
    generic_residue_field_coproduct_quasi_compact K ξ.of.obj.curve.total ξ.of.obj.curve.toBase
  have hqs : QuasiSeparated (Limits.Sigma.desc
      (fun Z : irreducibleComponents ξ.of.obj.curve.total =>
        ξ.of.obj.curve.total.fromSpecResidueField Z.property.1.genericPoint)) :=
    generic_residue_field_coproduct_quasi_separated K ξ.of.obj.curve.total ξ.of.obj.curve.toBase
  have hfin : IsFinite (Scheme.Hom.fromNormalization
      (Limits.Sigma.desc
        (fun Z : irreducibleComponents ξ.of.obj.curve.total =>
          ξ.of.obj.curve.total.fromSpecResidueField Z.property.1.genericPoint))) :=
    normalization_finite_at_generic_residue_field_coproduct K ξ.of.obj.curve.total
      ξ.of.obj.curve.toBase
  have hNoeth : AlgebraicGeometry.IsNoetherian (Scheme.Hom.normalization
      (Limits.Sigma.desc
        (fun Z : irreducibleComponents ξ.of.obj.curve.total =>
          ξ.of.obj.curve.total.fromSpecResidueField Z.property.1.genericPoint))) := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (Scheme.Hom.fromNormalization
        (Limits.Sigma.desc
          (fun Z : irreducibleComponents ξ.of.obj.curve.total =>
            ξ.of.obj.curve.total.fromSpecResidueField Z.property.1.genericPoint))
          ≫ ξ.of.obj.curve.toBase)
    __ := QuasiCompact.compactSpace_of_compactSpace (Scheme.Hom.fromNormalization
        (Limits.Sigma.desc
          (fun Z : irreducibleComponents ξ.of.obj.curve.total =>
            ξ.of.obj.curve.total.fromSpecResidueField Z.property.1.genericPoint))
          ≫ ξ.of.obj.curve.toBase) }
  have hPureRel : TauCeti.AlgebraicGeometry.PureRelativeDimension 1
      ξ.of.obj.curve.toBase := inferInstance
  have hpure : TauCeti.IsPureDimensional 1 ξ.of.obj.curve.total :=
    ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field
      ξ.of.obj.curve.toBase).mp hPureRel).2
  have hdim : ∀ W ∈ irreducibleComponents ξ.of.obj.curve.total,
      topologicalKrullDim W = 1 :=
    TauCeti.isPureDimensional_iff.mp hpure
  have hsmooth := normalization_component_smoothOfRelativeDimension_one K ξ.of.obj.curve.total
    ξ.of.obj.curve.toBase hdim
  refine ⟨markedMapFibreProjective K sY n ξ, hconn, hred, hgenus, hqc, hqs, ?_, ?_⟩
  · intro hqc' hqs'
    exact hNoeth
  · intro hqc' hqs' N ν hNoeth' Z C_Z
    haveI : AlgebraicGeometry.IsNoetherian N := hNoeth'
    refine ⟨?_,
      markedMapFibreNormalizationComponentsProjective K sY n ξ Z, ?_⟩
    · show SmoothOfRelativeDimension 1
        ((N.irreducibleComponentι Z.1 Z.2 ≫ ν) ≫ ξ.of.obj.curve.toBase)
      rw [Category.assoc]
      exact hsmooth Z.1 Z.2
    · exact IrreducibleSpace.connectedSpace (N.irreducibleComponent Z.1 Z.2)

end Stack

end HodgeAtoms
