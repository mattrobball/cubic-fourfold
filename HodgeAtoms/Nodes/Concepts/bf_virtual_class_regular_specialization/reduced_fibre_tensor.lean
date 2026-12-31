module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.TangentFibre

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- At a point with field stalk on a smooth fibre the residue extension
preserves reducedness of every reduced algebra on the base. -/
theorem regularSpecialization_reducedFibreTensor {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Smooth f] (x : X) (hx : IsField ((f.fiber (f x)).presheaf.stalk (f.asFiber x)))
    (A : Type) [CommRing A] [Algebra (Y.residueField (f x)) A] [IsReduced A] :
    letI := (f.residueFieldMap x).hom.toAlgebra
    IsReduced (X.residueField x ⊗[Y.residueField (f x)] A) := by
  let K := Y.residueField (f x)
  let Z := f.fiber (f x)
  let z : Z := f.asFiber x
  let g : Z ⟶ Spec K := f.fiberToSpecResidueField (f x)
  let a := (f.residueFieldMap x).hom.toAlgebra
  let b : Algebra K ((Spec K).presheaf.stalk (g z)) := StructureSheaf.stalkAlgebra (↥K) (g z)
  let c := ((g.stalkMap z).hom.comp (algebraMap K ((Spec K).presheaf.stalk (g z)))).toAlgebra
  have sm : Smooth g := by unfold g Scheme.Hom.fiberToSpecResidueField; infer_instance
  have hgeo : Algebra.IsGeometricallyReduced K (Z.presheaf.stalk z) :=
    (Stacks.AlgebraicGeometry.isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk g z).mp
      ((Stacks.AlgebraicGeometry.geometricallyReduced_iff_forall_isGeometricallyReducedAt g).mp
        inferInstance z)
  let v := Stacks.AlgebraicGeometry.fiberResidueFieldEquiv f x
  let u : Z.presheaf.stalk z ⟶ X.residueField x := Z.residue z ≫ CommRingCat.ofHom v.toRingHom
  have hu : (StructureSheaf.toStalk (↥K) (g z) ≫ g.stalkMap z) ≫ u =
      f.residueFieldMap x := by
    apply Spec.map_injective
    rw [Spec.map_comp _ u, Spec.map_comp (StructureSheaf.toStalk (↥K) (g z)), ← Spec.fromSpecStalk_eq' K ,
      Scheme.SpecMap_stalkMap_fromSpecStalk g (x := z),
      ← Category.assoc]
    unfold u
    rw [Spec.map_comp, Category.assoc]
    change (Spec.map (CommRingCat.ofHom v.toRingHom) ≫ Z.fromSpecResidueField z) ≫ g = _
    rw [Stacks.AlgebraicGeometry.fiberResidueFieldEquiv_spec, Scheme.Hom.asFiberHom_fiberToSpecResidueField]
  let d : Z.presheaf.stalk z →ₐ[K] X.residueField x :=
    { u.hom with commutes' := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hu) r }
  have hd : Function.Bijective d := by
    let field : Field (Z.presheaf.stalk z) := hx.toField
    exact v.bijective.comp ⟨(Z.residue z).hom.injective, Z.residue_surjective z⟩
  let e := AlgEquiv.ofBijective d hd
  have : Algebra.IsGeometricallyReduced K (X.residueField x) :=
    Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective
  exact TauCeti.isReduced_tensorProduct_of_isGeometricallyReduced A

end HodgeAtoms
