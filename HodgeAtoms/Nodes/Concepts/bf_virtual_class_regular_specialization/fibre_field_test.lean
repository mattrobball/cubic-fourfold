module

public import Mathlib.AlgebraicGeometry.ResidueField

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Field points over a prescribed residue field map are represented by
the residue extensions on the set-theoretic fibre, including inseparable ones. -/
theorem regularSpecialization_fibreFieldTest {X Y : Scheme.{0}} (p : X ⟶ Y) (y : Y)
    (F : Type) [Field F] [Algebra (Y.residueField y) F]
    (t : Spec (.of F) ⟶ X)
    (ht : t ≫ p = Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) F)) ≫
      Y.fromSpecResidueField y) :
    letI := fun x : {x : X // p x = y} =>
      ((Y.residueFieldCongr x.property).inv ≫ p.residueFieldMap x.val).hom.toAlgebra
    ∃! z : Σ x : {x : X // p x = y}, X.residueField x.val →ₐ[Y.residueField y] F,
      Spec.map (CommRingCat.ofHom z.2.toRingHom) ≫ X.fromSpecResidueField z.1.val = t := by
  let a := CommRingCat.ofHom (algebraMap (Y.residueField y) F)
  obtain ⟨⟨x, v⟩, he⟩ := (Scheme.SpecToEquivOfField F X).symm.surjective t
  change Spec.map v ≫ X.fromSpecResidueField x = t at he
  have hp : (⟨p x, p.residueFieldMap x ≫ v⟩ : Σ y, Y.residueField y ⟶ CommRingCat.of F) = ⟨y, a⟩ := by
    apply (Scheme.SpecToEquivOfField F Y).symm.injective
    change Spec.map (p.residueFieldMap x ≫ v) ≫ Y.fromSpecResidueField (p x) = _
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc, he, ht]
    rfl
  obtain ⟨h, hv⟩ := Scheme.SpecToEquivOfField_eq_iff.mp hp
  let z : {x : X // p x = y} := ⟨x, h⟩
  change p.residueFieldMap x ≫ v = (Y.residueFieldCongr h).hom ≫ a at hv
  let alg := ((Y.residueFieldCongr h).inv ≫ p.residueFieldMap x).hom.toAlgebra
  have ha : ((Y.residueFieldCongr h).inv ≫ p.residueFieldMap x) ≫ v = a := by
    rw [Category.assoc, hv, Iso.inv_hom_id_assoc]
  let u : X.residueField x →ₐ[Y.residueField y] F :=
    { v.hom with commutes' := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ha) r }
  refine ⟨⟨z, u⟩, he, ?_⟩
  rintro ⟨⟨x', h'⟩, w⟩ hw
  let alg' := ((Y.residueFieldCongr h').inv ≫ p.residueFieldMap x').hom.toAlgebra
  have eq : (⟨x', CommRingCat.ofHom w.toRingHom⟩ : Σ y, X.residueField y ⟶ CommRingCat.of F) = ⟨x, v⟩ :=
    (Scheme.SpecToEquivOfField F X).symm.injective (hw.trans he.symm)
  have hxx : x' = x := congrArg Sigma.fst eq
  subst x'
  have hw' : CommRingCat.ofHom w.toRingHom = v := (Sigma.mk.inj eq).2 |> eq_of_heq
  have heq : w = u := AlgHom.ext fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hw') r
  cases heq
  rfl

end HodgeAtoms
