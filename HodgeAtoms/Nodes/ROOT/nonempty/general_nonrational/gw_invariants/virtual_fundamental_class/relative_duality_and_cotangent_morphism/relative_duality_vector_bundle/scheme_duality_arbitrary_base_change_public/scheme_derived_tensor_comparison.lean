module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.stacks_kflat_of_isKFlat
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.KFlatInBothVariables
import StacksFrontier.Homology.KFlat.BifunctorTransportRepresentatives
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExistenceOnARingedSite
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.OnARingedSite
import Mathlib.CategoryTheory.Limits.Indization.LocallySmall
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
import StacksFrontier.Algebra.Homology.MapBifunctorNatIso
import TauCeti.Topology.Sheaves.Cohomology.Instances
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
import StacksFrontier.Topology.Sheaves.Cohomology.InvertibleDerivedAssocTot

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry

universe u v w u' v' w'

attribute [local instance] HasDerivedCategory.standard

local instance (priority := 1000) preservesSheafificationForgetAddCommGrpCatInst
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [UnivLE.{max u v, u}] :
    J.PreservesSheafification (forget AddCommGrpCat.{u}) :=
  Stacks.CategoryTheory.GrothendieckTopology.preservesSheafification_forget_addCommGrpCat J

local instance (priority := 1000) wEqualsLocallyBijectiveAddCommGrpCatInst
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [UnivLE.{max u v, u}] :
    J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat J

@[blueprint "scheme_derived_tensor_comparison"]
noncomputable def schemeDerivedTensorComparison (X : Scheme.{u}) :
    letI : HasDerivedCategory.{u + 1}
        (Stacks.DerivedTensor.RingedSite.Modules X.sheaf) :=
      HasDerivedCategory.standard _
    letI : MonoidalCategory
        (Stacks.DerivedTensor.RingedSite.DerivedModules X.sheaf) :=
      schemeDerivedMonoidal X
    MonoidalCategory.tensor
        (Stacks.DerivedTensor.RingedSite.DerivedModules X.sheaf) ≅
      Functor.uncurry.obj
        (Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor.{u, u + 1}
          X.sheaf) := by
  let R := X.sheaf
  let A := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)
  let hDerived : HasDerivedCategory.{u + 1} A := HasDerivedCategory.standard _
  letI : HasDerivedCategory.{u + 1} A := hDerived
  letI : HasDerivedCategory.{u + 1} (Stacks.DerivedTensor.RingedSite.Modules R) := hDerived
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  letI : MonoidalCategory (CochainComplex A ℤ) :=
    (SchemeFlatCochain.sourceData R).monoidal
  let S := (SchemeFlatCochain.sourceData R).flatKFlat
  letI : S.IsMonoidal := _root_.flat_kflat_monoidal_closure R
  let data := SchemeFlatCochain.localizationData.{u, u + 1} R
  let q : S.FullSubcategory ⥤ DerivedCategory A := S.ι ⋙ DerivedCategory.Q
  let eQ : data.functor ≅ q :=
    Functor.isoWhiskerLeft S.ι (DerivedCategory.quotientCompQhIso A)
  haveI : data.functor.IsLocalization data.weakEquivalences := data.isLocalization
  haveI : q.IsLocalization data.weakEquivalences :=
    Functor.IsLocalization.of_iso data.weakEquivalences eQ
  letI : q.Monoidal := _root_.HodgeAtoms.SchemeFlatCochain.quotientMonoidal.{u, u + 1} R
  let F := MonoidalCategory.curriedTensor A
  let G : A ⥤ A ⥤ A := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R
  letI : G.Additive := Stacks.SheafOfModules.Tensor.sheafTensor_additive R
  letI : ∀ M, (G.obj M).Additive :=
    fun M => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive R M
  let e : F ≅ G := Stacks.SheafOfModules.sheafTensorNatIso R
  let D := Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R
  let TC' : DerivedCategory A × DerivedCategory A ⥤ DerivedCategory A :=
    Functor.uncurry.obj D.tensor
  letI : ∀ (K L : CochainComplex A ℤ),
      HomologicalComplex.HasMapBifunctor K L G (ComplexShape.up ℤ) :=
    fun K L => Stacks.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor R K L
  let ηA : MonoidalCategory.tensor S.FullSubcategory ⋙ q ≅
      (S.ι.prod S.ι) ⋙
        Functor.uncurry.obj (G.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⋙
          DerivedCategory.Q :=
    NatIso.ofComponents
      (fun z => DerivedCategory.Q.mapIso
        (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso
          F G e z.1.obj z.2.obj))
      (by
        intro z z' f
        let fK := f.1.hom
        let fM := f.2.hom
        let eK :=
          Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso F G e
            z.1.obj z.2.obj
        let eK' :=
          Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso F G e
            z'.1.obj z'.2.obj
        have hsource :
            (MonoidalCategory.tensor S.FullSubcategory ⋙ q).map f =
              DerivedCategory.Q.map
                (HomologicalComplex.mapBifunctorMap fK fM F (ComplexShape.up ℤ)) := by
          rfl
        have he :
            DerivedCategory.Q.map
                (HomologicalComplex.mapBifunctorMap fK fM F (ComplexShape.up ℤ)) ≫
                (DerivedCategory.Q.mapIso eK').hom =
              (DerivedCategory.Q.mapIso eK).hom ≫
                DerivedCategory.Q.map
                  (HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ)) := by
          have hn :
              HomologicalComplex.mapBifunctorMap fK fM F (ComplexShape.up ℤ) ≫ eK'.hom =
                eK.hom ≫
                  HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ) :=
            Stacks.HomologicalComplex.mapBifunctorNatIso_hom_naturality
              z.1.obj z.2.obj (ComplexShape.up ℤ) e fK fM
          have h := congrArg DerivedCategory.Q.map hn
          simp only [Functor.map_comp, Functor.mapIso_hom, eK, eK'] at h
          exact h
        have he' :
            (MonoidalCategory.tensor S.FullSubcategory ⋙ q).map f ≫
                (DerivedCategory.Q.mapIso eK').hom =
              (DerivedCategory.Q.mapIso eK).hom ≫
                DerivedCategory.Q.map
                  (HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ)) := by
          rw [hsource]
          exact he
        have hmap : ((S.ι.prod S.ι) ⋙
              Functor.uncurry.obj (G.map₂HomologicalComplex (ComplexShape.up ℤ)
                (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⋙
                DerivedCategory.Q).map f =
            DerivedCategory.Q.map
              (HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ)) := by
          simp only [Functor.comp_map, Functor.prod_map, ObjectProperty.ι_map,
            Functor.uncurry_obj_map, fK, fM]
          rw [Stacks.HomologicalComplex.mapBifunctorMap_eq_map₂_comp]
        rw [hmap]
        exact he')
  let ηB : (S.ι.prod S.ι) ⋙
        Functor.uncurry.obj (G.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⋙
          DerivedCategory.Q ≅
      (q.prod q) ⋙ TC' :=
    NatIso.ofComponents
      (fun z => (D.comparison
            z.1.obj z.2.obj
            (HodgeAtoms.stacksIsKFlat_of_isKFlat R z.1.obj z.1.property.1)
            (HodgeAtoms.stacksIsKFlat_of_isKFlat R z.2.obj z.2.property.1)).symm)
      (by
        intro z z' f
        let fK := f.1.hom
        let fM := f.2.hom
        let c := D.comparison
            z.1.obj z.2.obj
            (HodgeAtoms.stacksIsKFlat_of_isKFlat R z.1.obj z.1.property.1)
            (HodgeAtoms.stacksIsKFlat_of_isKFlat R z.2.obj z.2.property.1)
        let c' := D.comparison
            z'.1.obj z'.2.obj
            (HodgeAtoms.stacksIsKFlat_of_isKFlat R z'.1.obj z'.1.property.1)
            (HodgeAtoms.stacksIsKFlat_of_isKFlat R z'.2.obj z'.2.property.1)
        have hc :
            (q.prod q ⋙ TC').map f ≫ c'.hom =
              c.hom ≫ DerivedCategory.Q.map
                (HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ)) := by
          have h := D.comparison_naturality
              fK fM
              (HodgeAtoms.stacksIsKFlat_of_isKFlat R z.1.obj z.1.property.1)
              (HodgeAtoms.stacksIsKFlat_of_isKFlat R z'.1.obj z'.1.property.1)
              (HodgeAtoms.stacksIsKFlat_of_isKFlat R z.2.obj z.2.property.1)
              (HodgeAtoms.stacksIsKFlat_of_isKFlat R z'.2.obj z'.2.property.1)
          have h2 : (q.prod q ⋙ TC').map f =
              (D.tensor.map (DerivedCategory.Q.map fK)).app
                  (DerivedCategory.Q.obj z.2.obj) ≫
                (D.tensor.obj (DerivedCategory.Q.obj z'.1.obj)).map
                  (DerivedCategory.Q.map fM) := rfl
          rw [h2]
          exact (Category.assoc _ _ _).trans h
        have solveInv : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {X Y X' Y' : C}
            (c : X ≅ Y)
            (c' : X' ≅ Y') (b : X ⟶ X') (a : Y ⟶ Y'),
            b ≫ c'.hom = c.hom ≫ a → a ≫ c'.inv = c.inv ≫ b := by
          intro C _ X Y X' Y' c c' b a hc
          rw [c'.comp_inv_eq, Category.assoc, hc, Iso.inv_hom_id_assoc]
        have hcinv :
            DerivedCategory.Q.map
                (HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ)) ≫ c'.inv =
              c.inv ≫ (q.prod q ⋙ TC').map f :=
          solveInv c c' _ _ hc
        have hmap : ((S.ι.prod S.ι) ⋙
              Functor.uncurry.obj (G.map₂HomologicalComplex (ComplexShape.up ℤ)
                (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⋙
                DerivedCategory.Q).map f =
            DerivedCategory.Q.map
              (HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ)) := by
          simp only [Functor.comp_map, Functor.prod_map, ObjectProperty.ι_map,
            Functor.uncurry_obj_map, fK, fM]
          rw [Stacks.HomologicalComplex.mapBifunctorMap_eq_map₂_comp]
        rw [hmap]
        exact hcinv)
  let η : MonoidalCategory.tensor S.FullSubcategory ⋙ q ≅
      (q.prod q) ⋙ TC' := ηA ≪≫ ηB
  haveI : (q.prod q).IsLocalization
      (data.weakEquivalences.prod data.weakEquivalences) := inferInstance
  let hff := Localization.fullyFaithfulWhiskeringLeft (q.prod q)
    (data.weakEquivalences.prod data.weakEquivalences) (DerivedCategory A)
  exact hff.preimageIso ((Functor.Monoidal.μNatIso q) ≪≫ η)


/-- The component of the derived tensor comparison at a pair of flat-term K-flat
complexes, after whiskering with the flat localization: it is the localization
tensorator, followed by the total-complex comparison for the sheaf tensor
isomorphism, followed by the inverse Stacks comparison. -/
@[blueprint "scheme_derived_tensor_comparison_whisker_app_of_flat"]
theorem schemeDerivedTensorComparison_whisker_app_of_flat (X : Scheme.{u})
    (K M : CochainComplex
      (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ℤ)
    (hK : K.IsKFlat ∧ ∀ i, Flat.{u} X.sheaf (K.X i))
    (hM : M.IsKFlat ∧ ∀ i, Flat.{u} X.sheaf (M.X i)) :
    letI : HasDerivedCategory.{u + 1}
        (Stacks.DerivedTensor.RingedSite.Modules X.sheaf) :=
      HasDerivedCategory.standard _
    letI : MonoidalCategory (DerivedCategory
        (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))) :=
      derived_monoidal_structure X.sheaf
    letI : MonoidalPreadditive
        (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) :=
      TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    letI : MonoidalCategory (CochainComplex
        (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ℤ) :=
      (SchemeFlatCochain.sourceData X.sheaf).monoidal
    let S := (SchemeFlatCochain.sourceData X.sheaf).flatKFlat
    letI : S.IsMonoidal := _root_.flat_kflat_monoidal_closure X.sheaf
    let q : S.FullSubcategory ⥤ DerivedCategory
        (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) :=
      S.ι ⋙ DerivedCategory.Q
    letI : q.Monoidal :=
      _root_.HodgeAtoms.SchemeFlatCochain.quotientMonoidal.{u, u + 1} X.sheaf
    let F := MonoidalCategory.curriedTensor
      (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
    let G : (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ⥤
        (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) ⥤
        (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) :=
      Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf
    letI : G.Additive := Stacks.SheafOfModules.Tensor.sheafTensor_additive X.sheaf
    letI : ∀ M, (G.obj M).Additive :=
      fun M => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive X.sheaf M
    letI : G.PreservesZeroMorphisms :=
      CategoryTheory.Functor.preservesZeroMorphisms_of_additive _
    letI : ∀ M, (G.obj M).PreservesZeroMorphisms :=
      fun M => CategoryTheory.Functor.preservesZeroMorphisms_of_additive _
    (Functor.whiskerLeft (q.prod q) (schemeDerivedTensorComparison X).hom).app
      (⟨K, hK⟩, ⟨M, hM⟩) =
      (Functor.Monoidal.μIso q ⟨K, hK⟩ ⟨M, hM⟩).hom ≫
        DerivedCategory.Q.map
          (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso
            F G (Stacks.SheafOfModules.sheafTensorNatIso X.sheaf) K M).hom ≫
        ((Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
            X.sheaf).comparison K M
          (HodgeAtoms.stacksIsKFlat_of_isKFlat X.sheaf K hK.1)
          (HodgeAtoms.stacksIsKFlat_of_isKFlat X.sheaf M hM.1)).inv := by
  let R := X.sheaf
  let A := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)
  let hDerived : HasDerivedCategory.{u + 1} A := HasDerivedCategory.standard _
  letI : HasDerivedCategory.{u + 1} A := hDerived
  letI : HasDerivedCategory.{u + 1} (Stacks.DerivedTensor.RingedSite.Modules R) := hDerived
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  letI : MonoidalCategory (CochainComplex A ℤ) :=
    (SchemeFlatCochain.sourceData R).monoidal
  let S := (SchemeFlatCochain.sourceData R).flatKFlat
  letI : S.IsMonoidal := _root_.flat_kflat_monoidal_closure R
  let data := SchemeFlatCochain.localizationData.{u, u + 1} R
  let q : S.FullSubcategory ⥤ DerivedCategory A := S.ι ⋙ DerivedCategory.Q
  let eQ : data.functor ≅ q :=
    Functor.isoWhiskerLeft S.ι (DerivedCategory.quotientCompQhIso A)
  haveI : data.functor.IsLocalization data.weakEquivalences := data.isLocalization
  haveI : q.IsLocalization data.weakEquivalences :=
    Functor.IsLocalization.of_iso data.weakEquivalences eQ
  letI : q.Monoidal := _root_.HodgeAtoms.SchemeFlatCochain.quotientMonoidal.{u, u + 1} R
  let F := MonoidalCategory.curriedTensor A
  let G : A ⥤ A ⥤ A := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} R
  letI : G.Additive := Stacks.SheafOfModules.Tensor.sheafTensor_additive R
  letI : ∀ M, (G.obj M).Additive :=
    fun M => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive R M
  let e : F ≅ G := Stacks.SheafOfModules.sheafTensorNatIso R
  let D := Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R
  let TC' : DerivedCategory A × DerivedCategory A ⥤ DerivedCategory A :=
    Functor.uncurry.obj D.tensor
  letI : ∀ (K L : CochainComplex A ℤ),
      HomologicalComplex.HasMapBifunctor K L G (ComplexShape.up ℤ) :=
    fun K L => Stacks.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor R K L
  let ηA : MonoidalCategory.tensor S.FullSubcategory ⋙ q ≅
      (S.ι.prod S.ι) ⋙
        Functor.uncurry.obj (G.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⋙
          DerivedCategory.Q :=
    NatIso.ofComponents
      (fun z => DerivedCategory.Q.mapIso
        (Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso
          F G e z.1.obj z.2.obj))
      (by
        intro z z' f
        let fK := f.1.hom
        let fM := f.2.hom
        let eK :=
          Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso F G e
            z.1.obj z.2.obj
        let eK' :=
          Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso F G e
            z'.1.obj z'.2.obj
        have hsource :
            (MonoidalCategory.tensor S.FullSubcategory ⋙ q).map f =
              DerivedCategory.Q.map
                (HomologicalComplex.mapBifunctorMap fK fM F (ComplexShape.up ℤ)) := by
          rfl
        have he :
            DerivedCategory.Q.map
                (HomologicalComplex.mapBifunctorMap fK fM F (ComplexShape.up ℤ)) ≫
                (DerivedCategory.Q.mapIso eK').hom =
              (DerivedCategory.Q.mapIso eK).hom ≫
                DerivedCategory.Q.map
                  (HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ)) := by
          have hn :
              HomologicalComplex.mapBifunctorMap fK fM F (ComplexShape.up ℤ) ≫ eK'.hom =
                eK.hom ≫
                  HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ) :=
            Stacks.HomologicalComplex.mapBifunctorNatIso_hom_naturality
              z.1.obj z.2.obj (ComplexShape.up ℤ) e fK fM
          have h := congrArg DerivedCategory.Q.map hn
          simp only [Functor.map_comp, Functor.mapIso_hom, eK, eK'] at h
          exact h
        have he' :
            (MonoidalCategory.tensor S.FullSubcategory ⋙ q).map f ≫
                (DerivedCategory.Q.mapIso eK').hom =
              (DerivedCategory.Q.mapIso eK).hom ≫
                DerivedCategory.Q.map
                  (HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ)) := by
          rw [hsource]
          exact he
        have hmap : ((S.ι.prod S.ι) ⋙
              Functor.uncurry.obj (G.map₂HomologicalComplex (ComplexShape.up ℤ)
                (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⋙
                DerivedCategory.Q).map f =
            DerivedCategory.Q.map
              (HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ)) := by
          simp only [Functor.comp_map, Functor.prod_map, ObjectProperty.ι_map,
            Functor.uncurry_obj_map, fK, fM]
          rw [Stacks.HomologicalComplex.mapBifunctorMap_eq_map₂_comp]
        rw [hmap]
        exact he')
  let ηB : (S.ι.prod S.ι) ⋙
        Functor.uncurry.obj (G.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⋙
          DerivedCategory.Q ≅
      (q.prod q) ⋙ TC' :=
    NatIso.ofComponents
      (fun z => (D.comparison
            z.1.obj z.2.obj
            (HodgeAtoms.stacksIsKFlat_of_isKFlat R z.1.obj z.1.property.1)
            (HodgeAtoms.stacksIsKFlat_of_isKFlat R z.2.obj z.2.property.1)).symm)
      (by
        intro z z' f
        let fK := f.1.hom
        let fM := f.2.hom
        let c := D.comparison
            z.1.obj z.2.obj
            (HodgeAtoms.stacksIsKFlat_of_isKFlat R z.1.obj z.1.property.1)
            (HodgeAtoms.stacksIsKFlat_of_isKFlat R z.2.obj z.2.property.1)
        let c' := D.comparison
            z'.1.obj z'.2.obj
            (HodgeAtoms.stacksIsKFlat_of_isKFlat R z'.1.obj z'.1.property.1)
            (HodgeAtoms.stacksIsKFlat_of_isKFlat R z'.2.obj z'.2.property.1)
        have hc :
            (q.prod q ⋙ TC').map f ≫ c'.hom =
              c.hom ≫ DerivedCategory.Q.map
                (HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ)) := by
          have h := D.comparison_naturality
              fK fM
              (HodgeAtoms.stacksIsKFlat_of_isKFlat R z.1.obj z.1.property.1)
              (HodgeAtoms.stacksIsKFlat_of_isKFlat R z'.1.obj z'.1.property.1)
              (HodgeAtoms.stacksIsKFlat_of_isKFlat R z.2.obj z.2.property.1)
              (HodgeAtoms.stacksIsKFlat_of_isKFlat R z'.2.obj z'.2.property.1)
          have h2 : (q.prod q ⋙ TC').map f =
              (D.tensor.map (DerivedCategory.Q.map fK)).app
                  (DerivedCategory.Q.obj z.2.obj) ≫
                (D.tensor.obj (DerivedCategory.Q.obj z'.1.obj)).map
                  (DerivedCategory.Q.map fM) := rfl
          rw [h2]
          exact (Category.assoc _ _ _).trans h
        have solveInv : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {X Y X' Y' : C}
            (c : X ≅ Y)
            (c' : X' ≅ Y') (b : X ⟶ X') (a : Y ⟶ Y'),
            b ≫ c'.hom = c.hom ≫ a → a ≫ c'.inv = c.inv ≫ b := by
          intro C _ X Y X' Y' c c' b a hc
          rw [c'.comp_inv_eq, Category.assoc, hc, Iso.inv_hom_id_assoc]
        have hcinv :
            DerivedCategory.Q.map
                (HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ)) ≫ c'.inv =
              c.inv ≫ (q.prod q ⋙ TC').map f :=
          solveInv c c' _ _ hc
        have hmap : ((S.ι.prod S.ι) ⋙
              Functor.uncurry.obj (G.map₂HomologicalComplex (ComplexShape.up ℤ)
                (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⋙
                DerivedCategory.Q).map f =
            DerivedCategory.Q.map
              (HomologicalComplex.mapBifunctorMap fK fM G (ComplexShape.up ℤ)) := by
          simp only [Functor.comp_map, Functor.prod_map, ObjectProperty.ι_map,
            Functor.uncurry_obj_map, fK, fM]
          rw [Stacks.HomologicalComplex.mapBifunctorMap_eq_map₂_comp]
        rw [hmap]
        exact hcinv)
  let η : MonoidalCategory.tensor S.FullSubcategory ⋙ q ≅
      (q.prod q) ⋙ TC' := ηA ≪≫ ηB
  haveI : (q.prod q).IsLocalization
      (data.weakEquivalences.prod data.weakEquivalences) := inferInstance
  let hff := Localization.fullyFaithfulWhiskeringLeft (q.prod q)
    (data.weakEquivalences.prod data.weakEquivalences) (DerivedCategory A)
  have hpre := hff.map_preimage ((Functor.Monoidal.μNatIso q) ≪≫ η).hom
  have happ := congrArg (fun α => α.app (⟨K, hK⟩, ⟨M, hM⟩)) hpre
  exact happ


end HodgeAtoms.Stack
