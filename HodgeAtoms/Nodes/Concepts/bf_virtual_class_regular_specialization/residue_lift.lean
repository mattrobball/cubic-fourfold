module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningPushoutInvertible

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- A field test of a pushed residue value lifts to the closed subscheme
and reads the same value on its other ambient scheme. -/
theorem regularSpecialization_residueLift {V T Y : Scheme.{0}}
    (t : T ⟶ V) [AlgebraicGeometry.IsClosedImmersion t] (l : T ⟶ Y)
    (y : V) (z : T) (e : y = t z) (s : V.residueField y) (r : Y.residueField (l z))
    (hs : t.residueFieldMap z ((V.residueFieldCongr e).hom s) = l.residueFieldMap z r)
    {L : Type} [Field L] (a : Spec (.of L) ⟶ Spec (V.residueField y)) :
    ∃ (b : Spec (.of L) ⟶ T) (c : Spec (.of L) ⟶ Spec (Y.residueField (l z))),
      b ≫ t = a ≫ V.fromSpecResidueField y ∧
      b ≫ l = c ≫ Y.fromSpecResidueField (l z) ∧
      a.appTop ((Scheme.ΓSpecIso _).inv s) = c.appTop ((Scheme.ΓSpecIso _).inv r) := by
  let φ := (V.residueFieldCongr e).hom ≫ t.residueFieldMap z
  have hφ : Spec.map φ ≫ V.fromSpecResidueField y = T.fromSpecResidueField z ≫ t := by
    unfold φ
    rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have : IsIso (t.residueFieldMap z) := Stacks.Pushout.isIso_residueFieldMap_of_isClosedImmersion t _
  let f := a ≫ inv (Spec.map φ)
  have hf : f ≫ Spec.map φ = a := by simp [f]
  refine ⟨f ≫ T.fromSpecResidueField z, f ≫ Spec.map (l.residueFieldMap z), ?_, ?_, ?_⟩
  · rw [← hf, Category.assoc f, Category.assoc f, hφ]
  · rw [Category.assoc f, Category.assoc f, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  · have h : (Spec.map φ).appTop ((Scheme.ΓSpecIso _).inv s) =
        (Spec.map (l.residueFieldMap z)).appTop ((Scheme.ΓSpecIso _).inv r) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) s).symm.trans
        ((congrArg (fun x => (Scheme.ΓSpecIso (T.residueField z)).inv x) hs).trans
          (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (l.residueFieldMap z)) r))
    rw [← hf, Scheme.Hom.comp_appTop f (Spec.map φ), Scheme.Hom.comp_appTop f (Spec.map (l.residueFieldMap z)),
      CommRingCat.comp_apply, CommRingCat.comp_apply, h]

end HodgeAtoms.Stack
