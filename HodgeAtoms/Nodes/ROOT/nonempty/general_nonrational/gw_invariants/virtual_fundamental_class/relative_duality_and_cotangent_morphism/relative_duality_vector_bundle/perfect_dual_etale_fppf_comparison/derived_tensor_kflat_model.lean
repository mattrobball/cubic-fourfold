module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_tensor_kflat_model_model_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_tensor_kflat_model_monoidal_lift

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms

universe u w

/-- For a K-flat complex `P` with flat terms, the derived tensor product with the image of `P`
is the endofunctor of the derived category induced by the cochain tensor product with `P`. -/
@[blueprint "derived_tensor_kflat_model"]
theorem derivedTensorKFlatModel
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) [P.IsKFlat]
    (hP : ∀ n, Flat R (P.X n)) :
    letI := derived_monoidal_structure R
    Nonempty (tensorLeft (DerivedCategory.Q.obj P) ≅ CochainComplex.kFlatTensor P) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let K := HomotopyCategory A (ComplexShape.up ℤ)
  let S : ObjectProperty K := fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
  let q : CochainComplex A ℤ ⥤ K := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let Pc := S.inverseImage q
  letI : Pc.IsMonoidal := flat_kflat_monoidal_closure R
  let qp : Pc.FullSubcategory ⥤ S.FullSubcategory := S.lift (Pc.ι ⋙ q) (fun X => X.property)
  let W := (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage Pc.ι
  let L := qp ⋙ (S.ι ⋙ DerivedCategory.Qh)
  let X : Pc.FullSubcategory := ⟨P,
    ⟨(by change CochainComplex.IsKFlat P; infer_instance),
      (by intro n; change Flat R (P.X n); exact hP n)⟩⟩
  letI : W.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  letI : L.IsLocalization W := flatCochainLocalization R
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  letI : Localization.Lifting L W (MonoidalCategory.tensorLeft X ⋙ L)
      (MonoidalCategory.tensorLeft (L.obj X)) := derivedTensorKFlatModelMonoidalLift R P hP
  let hModel := derivedTensorKFlatModelModelLift R P hP
  letI : Localization.Lifting L W (MonoidalCategory.tensorLeft X ⋙ L)
      (CochainComplex.kFlatTensor P) := ⟨Classical.choice hModel⟩
  let F := MonoidalCategory.tensorLeft X ⋙ L
  let e := Localization.liftNatIso L W F F
    (MonoidalCategory.tensorLeft (L.obj X)) (CochainComplex.kFlatTensor P) (Iso.refl F)
  let eQ : L.obj X ≅ DerivedCategory.Q.obj P := (DerivedCategory.quotientCompQhIso A).app P
  let eTensor : MonoidalCategory.tensorLeft (L.obj X) ≅
      MonoidalCategory.tensorLeft (DerivedCategory.Q.obj P) :=
    (MonoidalCategory.curriedTensor (DerivedCategory A)).mapIso eQ
  exact ⟨eTensor.symm ≪≫ e⟩

end HodgeAtoms
