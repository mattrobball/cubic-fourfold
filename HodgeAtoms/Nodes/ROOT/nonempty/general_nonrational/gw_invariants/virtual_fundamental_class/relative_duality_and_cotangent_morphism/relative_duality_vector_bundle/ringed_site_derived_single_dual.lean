module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.flat_cochain_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.unit_flat_terms
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import Mathlib.Algebra.Homology.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- For a flat sheaf of modules `V` on a small ringed site whose ordinary internal-Hom dual
`V^∨` is also flat, the canonical morphism from the degree-zero complex of `V^∨` to the
derived internal Hom from the degree-zero complex of `V` into the monoidal unit. -/
@[blueprint "ringed_site_derived_single_dual"]
def ringedSiteDerivedSingleDual
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (V : SheafOfModules.{u} (ringCatSheaf R))
    (hV : _root_.Flat R V)
    (hD : _root_.Flat R ((ihom V).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI := derived_monoidal_structure R
    letI := derivedSheafMonoidalClosedData R
    (DerivedCategory.singleFunctor A 0).obj ((ihom V).obj (𝟙_ A)) ⟶
      (ihom ((DerivedCategory.singleFunctor A 0).obj V)).obj (𝟙_ (DerivedCategory A)) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  letI : MonoidalClosed (DerivedCategory A) := derivedSheafMonoidalClosedData R
  let K := HomotopyCategory A (ComplexShape.up ℤ)
  let P_K : ObjectProperty K := fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, _root_.Flat R (X.as.X n)
  let q : CochainComplex A ℤ ⥤ K := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let P := P_K.inverseImage q
  let qp : P.FullSubcategory ⥤ P_K.FullSubcategory := P_K.lift (P.ι ⋙ q) (fun X => X.property)
  let L : P.FullSubcategory ⥤ DerivedCategory A := qp ⋙ (P_K.ι ⋙ DerivedCategory.Qh)
  let W := (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι
  letI : P.IsMonoidal := flat_kflat_monoidal_closure R
  letI : W.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  letI : L.IsLocalization W := flatCochainLocalization R
  letI : L.Monoidal :=
    (show (Localization.Monoidal.toMonoidalCategory L W (Iso.refl _)).Monoidal from inferInstance)
  let Q : P.FullSubcategory ⥤ DerivedCategory A := P.ι ⋙ DerivedCategory.Q
  let eL : L ≅ Q := Functor.isoWhiskerLeft P.ι (DerivedCategory.quotientCompQhIso A)
  letI : Q.Monoidal := Functor.Monoidal.transport eL
  have singleFlatKFlat : ∀ M : A, _root_.Flat R M →
      P ((CochainComplex.singleFunctor A 0).obj M) := fun M hM => by
    have : PreservesFiniteLimits (tensorLeft M) := hM.1
    refine ⟨CochainComplex.isKFlat_single_of_flat M 0, ?_⟩
    intro i
    by_cases hi : i = 0
    · subst i
      exact (exactFunctor A A).prop_of_iso
        ((tensoringLeft A).mapIso
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).symm) hM
    · let U := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
      have hU : IsZero (U.X 1) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ A) 1 (by decide)
      have hK := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi
      exact (exactFunctor A A).prop_of_iso
        ((tensoringLeft A).mapIso (hU.iso hK)) (unit_flat_terms R 1)
  let D : A := (ihom V).obj (𝟙_ A)
  let Kc : P.FullSubcategory :=
    ⟨(CochainComplex.singleFunctor A 0).obj V, singleFlatKFlat V hV⟩
  let Dc : P.FullSubcategory :=
    ⟨(CochainComplex.singleFunctor A 0).obj D, singleFlatKFlat D hD⟩
  let row := ((curriedTensor A).mapBifunctorSingleRowZeroNatIso V).app Dc.obj
  let sIso := (HomologicalComplex.singleMapHomologicalComplex (tensorLeft V)
    (ComplexShape.up ℤ) 0).app D
  let e : (DerivedCategory.singleFunctor A 0).obj V ⊗
      (DerivedCategory.singleFunctor A 0).obj D ≅
      (DerivedCategory.singleFunctor A 0).obj (V ⊗ D) :=
    Functor.Monoidal.μIso Q Kc Dc ≪≫ DerivedCategory.Q.mapIso (row ≪≫ sIso)
  let unitIso : 𝟙_ (DerivedCategory A) ≅ (DerivedCategory.singleFunctor A 0).obj (𝟙_ A) :=
    (DerivedCategory.quotientCompQhIso A).app (HomologicalComplex.tensorUnit A (ComplexShape.up ℤ))
  exact MonoidalClosed.curry
    (e.hom ≫ (DerivedCategory.singleFunctor A 0).map ((ihom.ev V).app (𝟙_ A)) ≫ unitIso.inv)

end HodgeAtoms
