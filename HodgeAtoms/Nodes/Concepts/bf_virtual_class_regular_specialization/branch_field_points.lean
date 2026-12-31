module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fibre_field_test
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The structure map of a field point represented by a branch is the
specified residue extension on the base. -/
theorem regularSpecialization_fibreFieldOver {X Y : Scheme.{0}} (p : X ⟶ Y) (y : Y)
    (F : Type) [Field F] [Algebra (Y.residueField y) F] (x : X) (h : p x = y) :
    letI := ((Y.residueFieldCongr h).inv ≫ p.residueFieldMap x).hom.toAlgebra
    ∀ u : X.residueField x →ₐ[Y.residueField y] F,
      (Spec.map (CommRingCat.ofHom u.toRingHom) ≫ X.fromSpecResidueField x) ≫ p =
        Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) F)) ≫ Y.fromSpecResidueField y := by
  subst y
  let alg := ((Y.residueFieldCongr (rfl : p x = p x)).inv ≫ p.residueFieldMap x).hom.toAlgebra
  intro u
  have ha : p.residueFieldMap x ≫ CommRingCat.ofHom u.toRingHom =
      CommRingCat.ofHom (algebraMap (Y.residueField (p x)) F) := by
    ext r
    exact u.commutes r
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc, ha]

set_option backward.isDefEq.respectTransparency false in
/-- A field point of the lower fibre over a chosen upper residue field
extension lifts uniquely to a branch of the Cartesian fibre. -/
theorem regularSpecialization_branchFieldPoints {X Y X' Y' : Scheme.{0}}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} {f : X' ⟶ X} {g : Y' ⟶ Y}
    (sq : IsPullback f p' p g) (y : Y')
    (F : Type) [Field F] [Algebra (Y'.residueField y) F]
    (t : Spec (.of F) ⟶ X)
    (ht : t ≫ p = (Spec.map (CommRingCat.ofHom (algebraMap (Y'.residueField y) F)) ≫
      Y'.fromSpecResidueField y) ≫ g) :
    letI := fun x : {x : X' // p' x = y} =>
      ((Y'.residueFieldCongr x.property).inv ≫ p'.residueFieldMap x.val).hom.toAlgebra
    ∃! z : Σ x : {x : X' // p' x = y}, X'.residueField x.val →ₐ[Y'.residueField y] F,
      (Spec.map (CommRingCat.ofHom z.2.toRingHom) ≫ X'.fromSpecResidueField z.1.val) ≫ f = t := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap (Y'.residueField y) F)) ≫ Y'.fromSpecResidueField y
  let b := sq.lift t a ht
  have hb : b ≫ p' = a := sq.lift_snd _ _ _
  obtain ⟨z, hz, uniq⟩ := regularSpecialization_fibreFieldTest p' y F b hb
  refine ⟨z, ?_, ?_⟩
  · exact (congrArg (fun l => l ≫ f) hz).trans (sq.lift_fst _ _ _)
  · intro w hw
    apply uniq
    apply sq.hom_ext
    · exact hw.trans (sq.lift_fst _ _ _).symm
    · exact (regularSpecialization_fibreFieldOver p' y F w.1.val w.1.property w.2).trans hb.symm

end HodgeAtoms
