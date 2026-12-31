module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_tensor_bifunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.tensor_preserves_qcoh_slice_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.tensor_preserves_qcoh_affine_slice
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

/-!
# The derived tensor product preserves quasi-coherent cohomology on a DM stack

New-layer restatement (all schemes of a universe `u`, no base) of the old `tensorPreservesQcoh`
(stated there over `Spec ℂ` at universe 0; nothing in it uses the complex numbers). The derived
tensor bifunctor is the general one on any small site with a sheaf of commutative rings
(`derivedTensorBifunctor`), which does not name any stack notion.
-/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Every pair of objects of the derived category is represented by flat-term K-flat complexes
`P`, `P'`, and the derived tensor product of the pair is then the localization of the total
tensor complex `P ⊗ P'`. -/
private theorem derivedTensorBifunctor_kflatModel {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) :
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) :=
      HasDerivedCategory.standard _
    ∀ (K L : DerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))),
    ∃ P P' : CochainComplex (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) ℤ,
      (CochainComplex.IsKFlat P ∧ ∀ n, Flat R (P.X n)) ∧
      (CochainComplex.IsKFlat P' ∧ ∀ n, Flat R (P'.X n)) ∧
      Nonempty (DerivedCategory.Q.obj P ≅ K) ∧ Nonempty (DerivedCategory.Q.obj P' ≅ L) ∧
      Nonempty (((derivedTensorBifunctor R).obj K).obj L ≅
        DerivedCategory.Q.obj
          ((((curriedTensor (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))).map₂CochainComplex).obj
            P).obj P')) := by
  let : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) :=
    HasDerivedCategory.standard _
  intro K L
  let A := SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)
  let Pp : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) :=
    fun K => CochainComplex.IsKFlat K.as ∧ ∀ i, Flat R (K.as.X i)
  let W := (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).inverseImage Pp.ι
  let Lf := Pp.ι ⋙ DerivedCategory.Qh
  have : Lf.IsLocalization W := (FlatKResolution.subcategory_localization R).2.2
  have hes : Lf.EssSurj := Localization.essSurj Lf W
  obtain ⟨X, ⟨eX⟩⟩ := hes.mem_essImage K
  obtain ⟨Y, ⟨eY⟩⟩ := hes.mem_essImage L
  refine ⟨X.obj.as, Y.obj.as, X.property, Y.property,
    ⟨(DerivedCategory.quotientCompQhIso A).symm.app X.obj.as ≪≫ eX⟩,
    ⟨(DerivedCategory.quotientCompQhIso A).symm.app Y.obj.as ≪≫ eY⟩, ⟨?_⟩⟩
  refine ((derivedTensorBifunctor R).mapIso eX.symm).app L ≪≫
    ((derivedTensorBifunctor R).obj (Lf.obj X)).mapIso eY.symm ≪≫ ?_
  have key : ∀ (F : Pp.FullSubcategory ⥤ Pp.FullSubcategory ⥤ DerivedCategory A)
      (hF : MorphismProperty.IsInvertedBy₂ W W F),
      ((Localization.lift₂ F hF Lf Lf).obj (Lf.obj X)).obj (Lf.obj Y) ≅ (F.obj X).obj Y :=
    fun F hF =>
      ((Localization.Lifting₂.iso Lf Lf W W F (Localization.lift₂ F hF Lf Lf)).app X).app Y
  unfold derivedTensorBifunctor
  exact key _ _

/-- On every Deligne--Mumford stack `X`, let `R` be the structure presheaf of `X_et` as a sheaf
of commutative rings (it is a sheaf by `structurePresheaf_isSheaf`). The derived tensor product
over `R` of any two objects of the derived category of `R`-modules whose cohomology sheaves are
quasi-coherent in every degree again has quasi-coherent cohomology sheaves in every degree. No
boundedness, perfectness or coherence hypothesis is imposed. -/
@[blueprint "def.stack_layer.users.relative_duality.tensor_preserves_qcoh"]
theorem tensorPreservesQcoh (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    let R : Sheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1} :=
      ⟨structurePresheaf X.toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_forget
          (J := etaleTopology X.toSchPseudofunctor) (P' := structurePresheaf X.toSchPseudofunctor)
          (s := forget CommRingCat)).2
          ((Presheaf.isSheaf_iff_isSheaf_forget
            (J := etaleTopology X.toSchPseudofunctor)
            (P' := structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
            (s := forget RingCat)).1 (structurePresheaf_isSheaf X))⟩
    let C := SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R)
    letI : HasDerivedCategory C := HasDerivedCategory.standard C
    ∀ (K L : DerivedCategory C),
      (∀ i : ℤ, (SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf R))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := C) (c := ComplexShape.up ℤ) i).obj K)) →
      (∀ i : ℤ, (SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf R))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := C) (c := ComplexShape.up ℤ) i).obj L)) →
      ∀ i : ℤ, (SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf R))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := C) (c := ComplexShape.up ℤ) i).obj
          (((derivedTensorBifunctor R).obj K).obj L)) := by
  intro R C K L hK hL i
  let : HasDerivedCategory C := HasDerivedCategory.standard C
  obtain ⟨P, P', hP, hP', ⟨eK⟩, ⟨eL⟩, ⟨eT⟩⟩ := derivedTensorBifunctor_kflatModel R K L
  have hPh : ∀ j : ℤ, (SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf R)) (P.homology j) :=
    fun j => (SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf R)).prop_of_iso
      ((HomologicalComplexUpToQuasiIso.homologyFunctor C (ComplexShape.up ℤ) j).mapIso eK.symm ≪≫
        (HomologicalComplexUpToQuasiIso.homologyFunctorFactors C (ComplexShape.up ℤ) j).app P)
      (hK j)
  have hP'h : ∀ j : ℤ, (SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf R)) (P'.homology j) :=
    fun j => (SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf R)).prop_of_iso
      ((HomologicalComplexUpToQuasiIso.homologyFunctor C (ComplexShape.up ℤ) j).mapIso eL.symm ≪≫
        (HomologicalComplexUpToQuasiIso.homologyFunctorFactors C (ComplexShape.up ℤ) j).app P')
      (hL j)
  refine (SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf R)).prop_of_iso
    ((HomologicalComplexUpToQuasiIso.homologyFunctor C (ComplexShape.up ℤ) i).mapIso eT.symm) ?_
  obtain ⟨I, U, hcov, haff⟩ := dmAffineEtale_coversTop X hX
  have hloc : ∀ k, SheafOfModules.IsQuasicoherent.{u + 1}
      (((HomologicalComplexUpToQuasiIso.homologyFunctor C (ComplexShape.up ℤ) i).obj
        (DerivedCategory.Q.obj
          ((((curriedTensor C).map₂CochainComplex).obj P).obj P'))).over (U k)) := by
    intro k
    obtain ⟨e⟩ := tensorHomologyOverIso R (U k) P P' i
    exact (SheafOfModules.isQuasicoherent ((TauCeti.SheafOfModules.ringCatSheaf R).over (U k))).prop_of_iso e.symm
      (tensorPreservesQcoh_affineSlice X hX P P' hP hP' hPh hP'h (U k) (haff k) i)
  exact SheafOfModules.IsQuasicoherent.of_coversTop
    ((HomologicalComplexUpToQuasiIso.homologyFunctor C (ComplexShape.up ℤ) i).obj
      (DerivedCategory.Q.obj ((((curriedTensor C).map₂CochainComplex).obj P).obj P'))) U hcov


end HodgeAtoms.Stack
