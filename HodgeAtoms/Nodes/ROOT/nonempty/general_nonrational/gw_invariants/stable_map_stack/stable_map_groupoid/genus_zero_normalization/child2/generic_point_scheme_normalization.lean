module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Coproduct
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Normalization.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u



/-- The normalization of a scheme in its generic-point scheme is isomorphic over it to the
normalization in the coproduct, indexed by the irreducible components, of the residue-field spectra
at their generic points. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization"]
theorem exists_fromGenericPointScheme_normalization_iso (D : Scheme.{u})
    [QuasiCompact D.fromGenericPointScheme] [QuasiSeparated D.fromGenericPointScheme]
    [QuasiCompact (Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint))]
    [QuasiSeparated (Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint))] :
    ∃ φ : D.fromGenericPointScheme.normalization ≅
        (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint)).normalization,
      φ.hom ≫ (Sigma.desc (fun Z : irreducibleComponents D =>
          D.fromSpecResidueField Z.property.1.genericPoint)).fromNormalization =
        D.fromGenericPointScheme.fromNormalization := by
  let g := Sigma.desc (fun Z : irreducibleComponents D =>
    D.fromSpecResidueField Z.property.1.genericPoint)
  let e : (∐ fun Z : irreducibleComponents D =>
      Spec (D.residueField Z.property.1.genericPoint)) ≅ D.genericPointScheme :=
    Limits.Sigma.reindex (genericPoints.equiv (α := D)).symm
      (fun x : genericPoints D => Spec (D.residueField x))
  have he : e.hom ≫ D.fromGenericPointScheme = g := by
    apply Limits.Sigma.hom_ext
    intro Z
    refine (Limits.Sigma.ι_reindex_hom_assoc (genericPoints.equiv (α := D)).symm
      (fun x : genericPoints D => Spec (D.residueField x)) Z D.fromGenericPointScheme).trans ?_
    rw [Scheme.ι_fromGenericPointScheme, Limits.Sigma.ι_comp_desc]
    rfl
  have he' : e.inv ≫ g = D.fromGenericPointScheme := by
    rw [Iso.inv_comp_eq, he]
  exact ⟨⟨D.fromGenericPointScheme.normalizationMap g e.inv he',
    g.normalizationMap D.fromGenericPointScheme e.hom he, by simp, by simp [g]⟩,
    D.fromGenericPointScheme.normalizationMap_fromNormalization g e.inv he'⟩

end HodgeAtoms
