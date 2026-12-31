module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_app.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_epsilon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.sourceData
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Order.Ring.Idempotent
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.Algebra.Module.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

@[expose] public section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe w u v

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The tensor comparison maps of the flat-term K-flat cochain pullback are natural in the first variable. -/
private theorem flatKFlatCochainPullbackLaxNatLeft
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    let F := flatKFlatCochainPullback R S φ
    ∀ {X Y : PcR.FullSubcategory} (f : X ⟶ Y) (X' : PcR.FullSubcategory),
      F.map f ▷ F.obj X' ≫ flatKFlatCochainPullbackMu R S φ Y X' =
        flatKFlatCochainPullbackMu R S φ X X' ≫ F.map (f ▷ X') := by
  intro PcR PcS F
  have : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  have : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  letI : (modulePullback R S φ).Additive := flatKFlatCochainPullbackMuCommAdditiveAux R S φ
  have hmu : ∀ (A B : PcR.FullSubcategory) (m : ℤ),
      (flatKFlatCochainPullbackMu R S φ A B).hom.f m = flatKFlatCochainPullbackMuApp R S φ A B m :=
    by
      intro A B m
      erw [flatKFlatCochainPullbackMu_eq]
      rfl
  have hFm : ∀ {A B : PcR.FullSubcategory} (g : A ⟶ B) (m : ℤ),
      (F.map g).hom.f m = (modulePullback R S φ).map (g.hom.f m) := fun _ _ => rfl
  intro X Y f X'
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f]
  erw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  rw [hmu, hmu, hFm, hFm]
  simp only [flatKFlatCochainPullbackMuApp_eq]
  erw [HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.ι_mapBifunctorDesc_assoc]
  erw [Category.assoc, ← Functor.map_comp]
  erw [HomologicalComplex.ι_mapBifunctorMap]
  simp only [HomologicalComplex.id_f, Functor.map_id, Category.id_comp,
    curriedTensor_map_app]
  erw [curriedTensor_map_app, Functor.LaxMonoidal.μ_natural_left_assoc, Functor.map_comp]
  rfl

/-- The tensor comparison maps of the flat-term K-flat cochain pullback are natural in the second variable. -/
private theorem flatKFlatCochainPullbackLaxNatRight
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    let PcR := (HodgeAtoms.SchemeFlatCochain.sourceData R).flatKFlat
    let PcS := (HodgeAtoms.SchemeFlatCochain.sourceData S).flatKFlat
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    letI : (ObjectProperty.inverseImage (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)) (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))).IsMonoidal := flat_kflat_monoidal_closure R
    letI : (ObjectProperty.inverseImage (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n)) (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))).IsMonoidal := flat_kflat_monoidal_closure S
    let F := flatKFlatCochainPullback R S φ
    ∀ {X Y : PcR.FullSubcategory} (X' : PcR.FullSubcategory) (f : X ⟶ Y),
      F.obj X' ◁ F.map f ≫ flatKFlatCochainPullbackMu R S φ X' Y =
        flatKFlatCochainPullbackMu R S φ X' X ≫ F.map (X' ◁ f) := by
  intro PcR PcS F
  have : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  have : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  letI : (modulePullback R S φ).Additive := flatKFlatCochainPullbackMuCommAdditiveAux R S φ
  have hmu : ∀ (A B : PcR.FullSubcategory) (m : ℤ),
      (flatKFlatCochainPullbackMu R S φ A B).hom.f m = flatKFlatCochainPullbackMuApp R S φ A B m :=
    by
      intro A B m
      erw [flatKFlatCochainPullbackMu_eq]
      rfl
  have hFm : ∀ {A B : PcR.FullSubcategory} (g : A ⟶ B) (m : ℤ),
      (F.map g).hom.f m = (modulePullback R S φ).map (g.hom.f m) := fun _ _ => rfl
  intro X Y X' f
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f]
  erw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  rw [hmu, hmu]
  erw [hFm, hFm]
  erw [flatKFlatCochainPullbackMuApp_eq, flatKFlatCochainPullbackMuApp_eq]
  erw [HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.ι_mapBifunctorDesc_assoc]
  erw [Category.assoc, ← Functor.map_comp]
  erw [HomologicalComplex.ι_mapBifunctorMap]
  simp only [HomologicalComplex.id_f, Functor.map_id, NatTrans.id_app, Category.id_comp,
    curriedTensor_obj_map]
  erw [Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_right_assoc (modulePullback R S φ)
    (X'.obj.X p) (f.hom.f q)]
  rfl

/-- In any preadditive monoidal category whose cochain complexes carry the standard total
tensor monoidal structure, the degree-m component of the complex associator is induced by the
associator in the underlying category. -/
private theorem cochainAssociatorHomF {E : Type u} [Category.{v} E] [Preadditive E]
    [MonoidalCategory E] [CategoryTheory.Limits.HasZeroObject E]
    [(curriedTensor E).PreservesZeroMorphisms]
    [∀ (X : E), ((curriedTensor E).obj X).PreservesZeroMorphisms]
    [(curriedTensor E).Additive]
    [∀ (X : E), ((curriedTensor E).obj X).Additive]
    [∀ (X₁ X₂ : GradedObject ℤ E), GradedObject.HasTensor X₁ X₂]
    [∀ (X₁ : E),
      CategoryTheory.Limits.PreservesColimit (Functor.empty.{0} E) ((curriedTensor E).obj X₁)]
    [∀ (X₂ : E),
      CategoryTheory.Limits.PreservesColimit (Functor.empty.{0} E) ((curriedTensor E).flip.obj X₂)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ E),
      GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    [∀ (X₁ X₂ X₃ : GradedObject ℤ E),
      GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ : GradedObject ℤ E),
      GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    (A B C' : CochainComplex E ℤ)
    [HasTensor A B] [HasTensor B C']
    [HasTensor (HomologicalComplex.tensorObj A B) C']
    [HasTensor A (HomologicalComplex.tensorObj B C')]
    [HasGoodTensor₁₂ A B C'] [HasGoodTensor₂₃ A B C'] (m : ℤ) :
    (α_ A B C').hom.f m =
      (HomologicalComplex.mapBifunctorAssociatorX
      (curriedAssociatorNatIso E) A B C' (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) m).hom := rfl

/-- For a lax monoidal functor G, if summand inclusions i12, i, i23, j and a map a satisfy
(i12 ▷ z) ≫ i ≫ a = α ≫ (x ◁ i23) ≫ j, then the corresponding composites of G's tensor
comparison maps with the images of these inclusions satisfy the same associativity relation. -/
private theorem laxMonoidal_assoc_summand {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] (G : A ⥤ B) [G.LaxMonoidal]
    {x y z T12 T T' T23 : A} (i12 : x ⊗ y ⟶ T12) (i : T12 ⊗ z ⟶ T) (a : T ⟶ T')
    (i23 : y ⊗ z ⟶ T23) (j : x ⊗ T23 ⟶ T')
    (key : i12 ▷ z ≫ i ≫ a = (α_ x y z).hom ≫ x ◁ i23 ≫ j) :
    (Functor.LaxMonoidal.μ G x y ≫ G.map i12) ▷ G.obj z ≫
        (Functor.LaxMonoidal.μ G T12 z ≫ G.map i) ≫ G.map a =
      (α_ (G.obj x) (G.obj y) (G.obj z)).hom ≫
        G.obj x ◁ (Functor.LaxMonoidal.μ G y z ≫ G.map i23) ≫
          Functor.LaxMonoidal.μ G x T23 ≫ G.map j := by
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc]
  rw [← G.map_comp, ← G.map_comp, key]
  simp only [Functor.map_comp, Functor.LaxMonoidal.associativity_assoc]

/-- The two explicitly ordered composites from the left-associated tensor of the three image
terms to the image of the degree-n term of `X ⊗ (Y ⊗ Z)` agree. -/
private theorem flatKFlatCochainPullbackLaxAssocSummand
    {C D : Type*} [Category C] [Category D] [Preadditive C]
    [MonoidalCategory C] [MonoidalCategory D] [CategoryTheory.Limits.HasZeroObject C]
    [CategoryTheory.Limits.HasZeroMorphisms D]
    [(curriedTensor C).PreservesZeroMorphisms]
    [∀ (X : C), ((curriedTensor C).obj X).PreservesZeroMorphisms]
    [(curriedTensor C).Additive]
    [∀ (X : C), ((curriedTensor C).obj X).Additive]
    (G : C ⥤ D) [G.PreservesZeroMorphisms] [G.LaxMonoidal]
    (X Y Z : CochainComplex C ℤ)
    [HasTensor X Y] [HasTensor Y Z]
    [HasTensor (HomologicalComplex.mapBifunctor X Y (curriedTensor C) (ComplexShape.up ℤ)) Z]
    [HasTensor X (HomologicalComplex.mapBifunctor Y Z (curriedTensor C) (ComplexShape.up ℤ))]
    [HasGoodTensor₁₂ X Y Z] [HasGoodTensor₂₃ X Y Z]
    (p q r n : ℤ) (h₁ : p + q + r = n) (h₂ : p + (q + r) = n) :
    let F := G.mapHomologicalComplex (ComplexShape.up ℤ)
    let T := HomologicalComplex.mapBifunctor X
      (HomologicalComplex.mapBifunctor Y Z (curriedTensor C) (ComplexShape.up ℤ))
      (curriedTensor C) (ComplexShape.up ℤ)
    let S := ((curriedTensor D).obj
      (((curriedTensor D).obj (G.obj (X.X p))).obj (G.obj (Y.X q)))).obj
      (G.obj (Z.X r))
    (((curriedTensor D).map
        (Functor.LaxMonoidal.μ G (X.X p) (Y.X q) ≫
          G.map (HomologicalComplex.ιMapBifunctor X Y (curriedTensor C) (ComplexShape.up ℤ)
            p q (p + q) rfl))).app (G.obj (Z.X r)) ≫
      (Functor.LaxMonoidal.μ G
        ((HomologicalComplex.mapBifunctor X Y (curriedTensor C) (ComplexShape.up ℤ)).X (p + q))
        (Z.X r) ≫
        G.map (HomologicalComplex.ιMapBifunctor
          (HomologicalComplex.mapBifunctor X Y (curriedTensor C) (ComplexShape.up ℤ)) Z
          (curriedTensor C) (ComplexShape.up ℤ) (p + q) r n h₁)) ≫
      G.map (HomologicalComplex.mapBifunctorAssociatorX (curriedAssociatorNatIso C)
        X Y Z (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) n).hom :
        S ⟶ G.obj (T.X n)) =
    ((((curriedAssociatorNatIso D).hom.app ((F.obj X).X p)).app ((F.obj Y).X q)).app
        ((F.obj Z).X r) ≫
      ((curriedTensor D).obj ((F.obj X).X p)).map
        (Functor.LaxMonoidal.μ G (Y.X q) (Z.X r) ≫
          G.map (Y.ιTensorObj Z q r (q + r) rfl)) ≫
      Functor.LaxMonoidal.μ G (X.X p)
        ((HomologicalComplex.mapBifunctor Y Z (curriedTensor C) (ComplexShape.up ℤ)).X (q + r)) ≫
        G.map (HomologicalComplex.ιMapBifunctor X
          (HomologicalComplex.mapBifunctor Y Z (curriedTensor C) (ComplexShape.up ℤ))
          (curriedTensor C) (ComplexShape.up ℤ) p (q + r) n h₂) :
          S ⟶ G.obj (T.X n)) := by
  intro F T S
  have key := HomologicalComplex.ι_mapBifunctorAssociatorX_hom
    (curriedAssociatorNatIso C) X Y Z
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) p q r n h₁
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ p q r (p + q) n rfl h₁,
    HomologicalComplex.mapBifunctor₂₃.ι_eq _ _ _ _ _ _ _ _ p q r (q + r) n rfl h₂] at key
  simp only [curriedTensor_map_app, curriedTensor_obj_map, curriedAssociatorNatIso_hom_app_app_app]
    at key ⊢
  rw [Category.assoc] at key
  exact laxMonoidal_assoc_summand G
      (HomologicalComplex.ιMapBifunctor X Y (curriedTensor C) (ComplexShape.up ℤ)
        p q (p + q) rfl)
      (HomologicalComplex.ιMapBifunctor
        (HomologicalComplex.mapBifunctor X Y (curriedTensor C) (ComplexShape.up ℤ)) Z
        (curriedTensor C) (ComplexShape.up ℤ) (p + q) r n h₁)
      (HomologicalComplex.mapBifunctorAssociatorX (curriedAssociatorNatIso C) X Y Z
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) n).hom
      (HomologicalComplex.ιMapBifunctor Y Z (curriedTensor C) (ComplexShape.up ℤ)
        q r (q + r) rfl)
      (HomologicalComplex.ιMapBifunctor X
        (HomologicalComplex.mapBifunctor Y Z (curriedTensor C) (ComplexShape.up ℤ))
        (curriedTensor C) (ComplexShape.up ℤ) p (q + r) n h₂)
      key

/-- Left side of the summand-wise associativity computation for the pullback tensor
comparison: restricted to the summand of degrees p, q, r, the left composite of the
associativity law is the composite of ordinary pullback tensor comparison maps. -/
private theorem flatKFlatCochainPullbackLaxAssocLeft
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    let F := flatKFlatCochainPullback R S φ
    letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
    ∀ (X Y Z : PcR.FullSubcategory) (p q r n : ℤ)
      (h : (ComplexShape.up ℤ).r (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (p, q, r) = n) (h₁ : p + q + r = n) (h₂ : p + (q + r) = n),
      HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (SheafOfModules.{w} (ringCatSheaf S)))
          (curriedTensor (SheafOfModules.{w} (ringCatSheaf S))) (F.obj X).obj (F.obj Y).obj
          (F.obj Z).obj (ComplexShape.up ℤ) (ComplexShape.up ℤ) p q r n h ≫
        (flatKFlatCochainPullbackMu R S φ X Y ▷ F.obj Z).hom.f n ≫
        (flatKFlatCochainPullbackMu R S φ (X ⊗ Y) Z).hom.f n ≫ (F.map (α_ X Y Z).hom).hom.f n =
      ((curriedTensor (SheafOfModules.{w} (ringCatSheaf S))).map
          (Functor.LaxMonoidal.μ (modulePullback R S φ) (X.obj.X p) (Y.obj.X q) ≫
            (modulePullback R S φ).map (X.obj.ιTensorObj Y.obj p q (p + q) rfl))).app
          ((F.obj Z).obj.X r) ≫
        (Functor.LaxMonoidal.μ (modulePullback R S φ) ((X ⊗ Y).obj.X (p + q)) (Z.obj.X r) ≫
          (modulePullback R S φ).map ((X ⊗ Y).obj.ιTensorObj Z.obj (p + q) r n h₁)) ≫
        (modulePullback R S φ).map (HomologicalComplex.mapBifunctorAssociatorX
          (curriedAssociatorNatIso (SheafOfModules.{w} (ringCatSheaf R))) X.obj Y.obj Z.obj
          (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) n).hom := by
  intro PcR PcS F X Y Z p q r n h h₁ h₂
  have : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  have : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  letI : (modulePullback R S φ).Additive := flatKFlatCochainPullbackMuCommAdditiveAux R S φ
  have hmu : ∀ (A B : PcR.FullSubcategory) (m : ℤ),
      (flatKFlatCochainPullbackMu R S φ A B).hom.f m = flatKFlatCochainPullbackMuApp R S φ A B m :=
    by
      intro A B m
      erw [flatKFlatCochainPullbackMu_eq]
      rfl
  have hFm : ∀ {A B : PcR.FullSubcategory} (g : A ⟶ B) (m : ℤ),
      (F.map g).hom.f m = (modulePullback R S φ).map (g.hom.f m) := fun _ _ => rfl
  have hαR : ∀ (A B C' : PcR.FullSubcategory) (m : ℤ),
      (α_ A B C').hom.hom.f m = (HomologicalComplex.mapBifunctorAssociatorX
        (curriedAssociatorNatIso (SheafOfModules.{w} (ringCatSheaf R))) A.obj B.obj C'.obj
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) m).hom :=
    fun A B C' m => cochainAssociatorHomF
      (E := SheafOfModules.{w} (ringCatSheaf R)) A.obj B.obj C'.obj m
  rw [hFm, hαR]
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ p q r (p + q) n rfl h₁]
  simp only [Category.assoc]
  erw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  rw [hmu, hmu]
  simp only [flatKFlatCochainPullbackMuApp_eq]
  simp only [HomologicalComplex.id_f, Functor.map_id, Category.id_comp]
  erw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
  erw [← NatTrans.comp_app_assoc, ← Functor.map_comp, HomologicalComplex.ι_mapBifunctorDesc]
  rfl

/-- Right side of the summand-wise associativity computation for the pullback tensor
comparison: restricted to the summand of degrees p, q, r, the right composite of the
associativity law is the associator followed by ordinary pullback tensor comparison maps. -/
private theorem flatKFlatCochainPullbackLaxAssocRight
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    let F := flatKFlatCochainPullback R S φ
    letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
    ∀ (X Y Z : PcR.FullSubcategory) (p q r n : ℤ)
      (h : (ComplexShape.up ℤ).r (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (p, q, r) = n) (h₁ : p + q + r = n) (h₂ : p + (q + r) = n),
      HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor (SheafOfModules.{w} (ringCatSheaf S)))
          (curriedTensor (SheafOfModules.{w} (ringCatSheaf S))) (F.obj X).obj (F.obj Y).obj
          (F.obj Z).obj (ComplexShape.up ℤ) (ComplexShape.up ℤ) p q r n h ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom.hom.f n ≫
        (F.obj X ◁ flatKFlatCochainPullbackMu R S φ Y Z).hom.f n ≫
        (flatKFlatCochainPullbackMu R S φ X (Y ⊗ Z)).hom.f n =
      (((curriedAssociatorNatIso (SheafOfModules.{w} (ringCatSheaf S))).hom.app
            ((F.obj X).obj.X p)).app ((F.obj Y).obj.X q)).app ((F.obj Z).obj.X r) ≫
        ((curriedTensor (SheafOfModules.{w} (ringCatSheaf S))).obj ((F.obj X).obj.X p)).map
          (Functor.LaxMonoidal.μ (modulePullback R S φ) (Y.obj.X q) (Z.obj.X r) ≫
            (modulePullback R S φ).map (Y.obj.ιTensorObj Z.obj q r (q + r) rfl)) ≫
        Functor.LaxMonoidal.μ (modulePullback R S φ) (X.obj.X p) ((Y ⊗ Z).obj.X (q + r)) ≫
          (modulePullback R S φ).map (X.obj.ιTensorObj (Y ⊗ Z).obj p (q + r) n h₂) := by
  intro PcR PcS F X Y Z p q r n h h₁ h₂
  have : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  have : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  letI : (modulePullback R S φ).Additive := flatKFlatCochainPullbackMuCommAdditiveAux R S φ
  have hmu : ∀ (A B : PcR.FullSubcategory) (m : ℤ),
      (flatKFlatCochainPullbackMu R S φ A B).hom.f m = flatKFlatCochainPullbackMuApp R S φ A B m :=
    by
      intro A B m
      erw [flatKFlatCochainPullbackMu_eq]
      rfl
  have hFm : ∀ {A B : PcR.FullSubcategory} (g : A ⟶ B) (m : ℤ),
      (F.map g).hom.f m = (modulePullback R S φ).map (g.hom.f m) := fun _ _ => rfl
  have hαS : ∀ (A B C' : PcS.FullSubcategory) (m : ℤ),
      (α_ A B C').hom.hom.f m = (HomologicalComplex.mapBifunctorAssociatorX
        (curriedAssociatorNatIso (SheafOfModules.{w} (ringCatSheaf S))) A.obj B.obj C'.obj
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) m).hom :=
    fun A B C' m => cochainAssociatorHomF
      (E := SheafOfModules.{w} (ringCatSheaf S)) A.obj B.obj C'.obj m
  rw [hαS, HomologicalComplex.ι_mapBifunctorAssociatorX_hom_assoc]
  rw [HomologicalComplex.mapBifunctor₂₃.ι_eq _ _ _ _ _ _ _ _ p q r (q + r) n rfl h₂]
  simp only [Category.assoc]
  erw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  rw [hmu, hmu]
  simp only [flatKFlatCochainPullbackMuApp_eq]
  simp only [HomologicalComplex.id_f, Functor.map_id, Category.id_comp]
  erw [NatTrans.id_app, Category.id_comp]
  erw [← Functor.map_comp_assoc, HomologicalComplex.ι_mapBifunctorDesc,
    HomologicalComplex.ι_mapBifunctorDesc]
  rfl

/-- The tensor comparison maps of the flat-term K-flat cochain pullback satisfy the associativity law. -/
private theorem flatKFlatCochainPullbackLaxAssoc
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    let F := flatKFlatCochainPullback R S φ
    ∀ X Y Z : PcR.FullSubcategory,
      flatKFlatCochainPullbackMu R S φ X Y ▷ F.obj Z ≫
        flatKFlatCochainPullbackMu R S φ (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        F.obj X ◁ flatKFlatCochainPullbackMu R S φ Y Z ≫
        flatKFlatCochainPullbackMu R S φ X (Y ⊗ Z) := by
  intro PcR PcS F
  have : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  have : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  letI : (modulePullback R S φ).Additive := flatKFlatCochainPullbackMuCommAdditiveAux R S φ
  have hmu : ∀ (A B : PcR.FullSubcategory) (m : ℤ),
      (flatKFlatCochainPullbackMu R S φ A B).hom.f m = flatKFlatCochainPullbackMuApp R S φ A B m :=
    by
      intro A B m
      erw [flatKFlatCochainPullbackMu_eq]
      rfl
  have hFm : ∀ {A B : PcR.FullSubcategory} (g : A ⟶ B) (m : ℤ),
      (F.map g).hom.f m = (modulePullback R S φ).map (g.hom.f m) := fun _ _ => rfl
  intro X Y Z
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro p q r h
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f]
  have h₁ : p + q + r = n := h
  have h₂ : p + (q + r) = n := by omega
  rw [flatKFlatCochainPullbackLaxAssocLeft R S φ X Y Z p q r n h h₁ h₂,
    flatKFlatCochainPullbackLaxAssocRight R S φ X Y Z p q r n h h₁ h₂]
  have key := HomologicalComplex.ι_mapBifunctorAssociatorX_hom
    (curriedAssociatorNatIso (SheafOfModules.{w} (ringCatSheaf R)))
    X.obj Y.obj Z.obj (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    p q r n h₁
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ p q r (p + q) n rfl h₁,
    HomologicalComplex.mapBifunctor₂₃.ι_eq _ _ _ _ _ _ _ _ p q r (q + r) n rfl h₂] at key
  simp only [curriedTensor_map_app, curriedTensor_obj_map,
    curriedAssociatorNatIso_hom_app_app_app] at key ⊢
  exact laxMonoidal_assoc_summand (modulePullback R S φ) _ _ _ _ _ key

/-- The unit and tensor comparison maps of the flat-term K-flat cochain pullback satisfy the left unitality law. -/
private theorem flatKFlatCochainPullbackLaxLeftUnit
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    let F := flatKFlatCochainPullback R S φ
    ∀ X : PcR.FullSubcategory,
      (λ_ (F.obj X)).hom =
        flatKFlatCochainPullbackEpsilon R S φ ▷ F.obj X ≫
          flatKFlatCochainPullbackMu R S φ (𝟙_ PcR.FullSubcategory) X ≫
          F.map (λ_ X).hom := by
  intro PcR PcS F
  have : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  have : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  letI : (modulePullback R S φ).Additive := flatKFlatCochainPullbackMuCommAdditiveAux R S φ
  have hmu : ∀ (A B : PcR.FullSubcategory) (m : ℤ),
      (flatKFlatCochainPullbackMu R S φ A B).hom.f m = flatKFlatCochainPullbackMuApp R S φ A B m :=
    by
      intro A B m
      erw [flatKFlatCochainPullbackMu_eq]
      rfl
  have hFm : ∀ {A B : PcR.FullSubcategory} (g : A ⟶ B) (m : ℤ),
      (F.map g).hom.f m = (modulePullback R S φ).map (g.hom.f m) := fun _ _ => rfl
  intro X
  letI : MonoidalPreadditive (SheafOfModules.{w} (ringCatSheaf S)) :=
    TauCeti.SheafOfModules.monoidalPreadditive S
  have hlamS : ∀ (K : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ) (i : ℤ) (hi),
      HomologicalComplex.ιTensorObj (HomologicalComplex.tensorUnit _ (ComplexShape.up ℤ)) K 0 i i
          hi ≫ (λ_ K).hom.f i =
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ _)).hom ▷ K.X i) ≫
          (λ_ (K.X i)).hom := by
    intro K i hi
    rw [← cancel_mono ((λ_ K).inv.f i)]
    simp only [Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
      HomologicalComplex.id_f]
    erw [Category.comp_id]
    erw [show (λ_ K).inv.f i = (HomologicalComplex.leftUnitor' K).inv i from rfl,
      HomologicalComplex.leftUnitor'_inv]
    simp
  have hlamR : ∀ (K : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) (i : ℤ) (hi),
      HomologicalComplex.ιTensorObj (HomologicalComplex.tensorUnit _ (ComplexShape.up ℤ)) K 0 i i
          hi ≫ (λ_ K).hom.f i =
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ _)).hom ▷ K.X i) ≫
          (λ_ (K.X i)).hom := by
    intro K i hi
    rw [← cancel_mono ((λ_ K).inv.f i)]
    simp only [Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
      HomologicalComplex.id_f]
    erw [Category.comp_id]
    erw [show (λ_ K).inv.f i = (HomologicalComplex.leftUnitor' K).inv i from rfl,
      HomologicalComplex.leftUnitor'_inv]
    simp
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f]
  by_cases hp : p = 0
  · subst hp
    have hq : q = n := by change 0 + q = n at h; omega
    subst hq
    have hε : (flatKFlatCochainPullbackEpsilon R S φ).hom.f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ _)).hom ≫
          (Functor.LaxMonoidal.ε (modulePullback R S φ) ≫ (modulePullback R S φ).map
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ _)).inv) :=
      HomologicalComplex.mkHomFromSingle_f _ (flatKFlatCochainPullbackEpsilonComm R S φ)
    erw [hlamS (F.obj X).obj q h]
    erw [HomologicalComplex.ι_mapBifunctorMap_assoc]
    rw [hmu, hFm]
    simp only [flatKFlatCochainPullbackMuApp_eq]
    erw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
    erw [Category.assoc, ← Functor.map_comp, hlamR X.obj q h]
    simp only [HomologicalComplex.id_f, Functor.map_id, Category.id_comp, curriedTensor_map_app]
    erw [hε]
    have hunit : ∀ (A UR : SheafOfModules.{w} (ringCatSheaf R))
        (US : SheafOfModules.{w} (ringCatSheaf S)) (sR : UR ≅ 𝟙_ _) (sS : US ≅ 𝟙_ _),
        sS.hom ▷ (modulePullback R S φ).obj A ≫ (λ_ ((modulePullback R S φ).obj A)).hom =
          (sS.hom ≫ Functor.LaxMonoidal.ε (modulePullback R S φ) ≫
            (modulePullback R S φ).map sR.inv) ▷ (modulePullback R S φ).obj A ≫
            Functor.LaxMonoidal.μ (modulePullback R S φ) UR A ≫
              (modulePullback R S φ).map (sR.hom ▷ A ≫ (λ_ A).hom) := by
      intro A UR US sR sS
      simp only [MonoidalCategory.comp_whiskerRight, Category.assoc,
        Functor.LaxMonoidal.μ_natural_left_assoc]
      rw [← Functor.map_comp, ← MonoidalCategory.comp_whiskerRight_assoc sR.inv sR.hom,
        Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
        Functor.LaxMonoidal.left_unitality]
    exact hunit _ _ _ _ _
  · have hz : Limits.IsZero (((HomologicalComplex.single (SheafOfModules.{w} (ringCatSheaf S))
        (ComplexShape.up ℤ) 0).obj (𝟙_ _)).X p ⊗ ((F.obj X).obj.X q)) := by
      have h0 := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) p hp
      rw [Limits.IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, h0.eq_of_src (𝟙 _) 0,
        MonoidalPreadditive.zero_whiskerRight]
    exact hz.eq_of_src _ _

/-- The unit and tensor comparison maps of the flat-term K-flat cochain pullback satisfy the right unitality law. -/
private theorem flatKFlatCochainPullbackLaxRightUnit
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    let F := flatKFlatCochainPullback R S φ
    ∀ X : PcR.FullSubcategory,
      (ρ_ (F.obj X)).hom =
        F.obj X ◁ flatKFlatCochainPullbackEpsilon R S φ ≫
          flatKFlatCochainPullbackMu R S φ X (𝟙_ PcR.FullSubcategory) ≫
          F.map (ρ_ X).hom := by
  intro PcR PcS F
  have : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  have : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  letI : (modulePullback R S φ).Additive := flatKFlatCochainPullbackMuCommAdditiveAux R S φ
  have hmu : ∀ (A B : PcR.FullSubcategory) (m : ℤ),
      (flatKFlatCochainPullbackMu R S φ A B).hom.f m = flatKFlatCochainPullbackMuApp R S φ A B m :=
    by
      intro A B m
      erw [flatKFlatCochainPullbackMu_eq]
      rfl
  have hFm : ∀ {A B : PcR.FullSubcategory} (g : A ⟶ B) (m : ℤ),
      (F.map g).hom.f m = (modulePullback R S φ).map (g.hom.f m) := fun _ _ => rfl
  intro X
  letI : MonoidalPreadditive (SheafOfModules.{w} (ringCatSheaf S)) :=
    TauCeti.SheafOfModules.monoidalPreadditive S
  have hrhoS : ∀ (K : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ) (i : ℤ) (hi),
      HomologicalComplex.ιTensorObj K (HomologicalComplex.tensorUnit _ (ComplexShape.up ℤ)) i 0 i
          hi ≫ (ρ_ K).hom.f i =
        (K.X i ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ _)).hom) ≫
          (ρ_ (K.X i)).hom := by
    intro K i hi
    rw [← cancel_mono ((ρ_ K).inv.f i)]
    simp only [Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
      HomologicalComplex.id_f]
    erw [Category.comp_id]
    erw [show (ρ_ K).inv.f i = (HomologicalComplex.rightUnitor' K).inv i from rfl,
      HomologicalComplex.rightUnitor'_inv]
    simp
  have hrhoR : ∀ (K : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) (i : ℤ) (hi),
      HomologicalComplex.ιTensorObj K (HomologicalComplex.tensorUnit _ (ComplexShape.up ℤ)) i 0 i
          hi ≫ (ρ_ K).hom.f i =
        (K.X i ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ _)).hom) ≫
          (ρ_ (K.X i)).hom := by
    intro K i hi
    rw [← cancel_mono ((ρ_ K).inv.f i)]
    simp only [Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
      HomologicalComplex.id_f]
    erw [Category.comp_id]
    erw [show (ρ_ K).inv.f i = (HomologicalComplex.rightUnitor' K).inv i from rfl,
      HomologicalComplex.rightUnitor'_inv]
    simp
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f]
  by_cases hq : q = 0
  · subst hq
    have hp : p = n := by change p + 0 = n at h; omega
    subst hp
    have hε : (flatKFlatCochainPullbackEpsilon R S φ).hom.f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ _)).hom ≫
          (Functor.LaxMonoidal.ε (modulePullback R S φ) ≫ (modulePullback R S φ).map
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ _)).inv) :=
      HomologicalComplex.mkHomFromSingle_f _ (flatKFlatCochainPullbackEpsilonComm R S φ)
    erw [hrhoS (F.obj X).obj p h]
    erw [HomologicalComplex.ι_mapBifunctorMap_assoc]
    rw [hmu, hFm]
    simp only [flatKFlatCochainPullbackMuApp_eq]
    erw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
    erw [Category.assoc, ← Functor.map_comp, hrhoR X.obj p h]
    simp only [HomologicalComplex.id_f, Functor.map_id, NatTrans.id_app, Category.id_comp,
      curriedTensor_obj_map]
    erw [hε]
    have hunit : ∀ (A UR : SheafOfModules.{w} (ringCatSheaf R))
        (US : SheafOfModules.{w} (ringCatSheaf S)) (sR : UR ≅ 𝟙_ _) (sS : US ≅ 𝟙_ _),
        (modulePullback R S φ).obj A ◁ sS.hom ≫ (ρ_ ((modulePullback R S φ).obj A)).hom =
          (modulePullback R S φ).obj A ◁ (sS.hom ≫ Functor.LaxMonoidal.ε (modulePullback R S φ) ≫
            (modulePullback R S φ).map sR.inv) ≫
            Functor.LaxMonoidal.μ (modulePullback R S φ) A UR ≫
              (modulePullback R S φ).map (A ◁ sR.hom ≫ (ρ_ A).hom) := by
      intro A UR US sR sS
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Functor.LaxMonoidal.μ_natural_right_assoc]
      rw [← Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp_assoc A sR.inv sR.hom,
        Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Functor.LaxMonoidal.right_unitality]
    exact hunit _ _ _ _ _
  · have hz : Limits.IsZero (((F.obj X).obj.X p) ⊗
        ((HomologicalComplex.single (SheafOfModules.{w} (ringCatSheaf S))
        (ComplexShape.up ℤ) 0).obj (𝟙_ _)).X q) := by
      have h0 := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) q hq
      rw [Limits.IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, h0.eq_of_src (𝟙 _) 0,
        MonoidalPreadditive.whiskerLeft_zero]
    exact hz.eq_of_src _ _

/-- The unit comparison map of the flat-term K-flat cochain pullback is an isomorphism. -/
private theorem flatKFlatCochainPullbackEpsilonIsIso
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    let F := flatKFlatCochainPullback R S φ
    IsIso (flatKFlatCochainPullbackEpsilon R S φ) := by
  intro PcR PcS F
  have : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  have : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  letI : (modulePullback R S φ).Additive := flatKFlatCochainPullbackMuCommAdditiveAux R S φ
  have hmu : ∀ (A B : PcR.FullSubcategory) (m : ℤ),
      (flatKFlatCochainPullbackMu R S φ A B).hom.f m = flatKFlatCochainPullbackMuApp R S φ A B m :=
    by
      intro A B m
      erw [flatKFlatCochainPullbackMu_eq]
      rfl
  have hFm : ∀ {A B : PcR.FullSubcategory} (g : A ⟶ B) (m : ℤ),
      (F.map g).hom.f m = (modulePullback R S φ).map (g.hom.f m) := fun _ _ => rfl
  have hε : (flatKFlatCochainPullbackEpsilon R S φ).hom.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ _)).hom ≫
        (Functor.LaxMonoidal.ε (modulePullback R S φ) ≫ (modulePullback R S φ).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ _)).inv) :=
    HomologicalComplex.mkHomFromSingle_f _ (flatKFlatCochainPullbackEpsilonComm R S φ)
  have comps : ∀ n, IsIso ((flatKFlatCochainPullbackEpsilon R S φ).hom.f n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [hε]
      haveI h1 : IsIso (Functor.LaxMonoidal.ε (modulePullback R S φ)) :=
        ⟨⟨Functor.OplaxMonoidal.η _, Functor.Monoidal.ε_η _, Functor.Monoidal.η_ε _⟩⟩
      haveI h2 : IsIso ((modulePullback R S φ).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).inv) := inferInstance
      haveI h3 : IsIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).hom := inferInstance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h3 (@IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2)
    · have h0 := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) n hn
      have h1 := (modulePullback R S φ).map_isZero (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℤ) 0 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) n hn)
      exact h0.isIso h1 _
  have key : IsIso (flatKFlatCochainPullbackEpsilon R S φ).hom :=
    HomologicalComplex.Hom.isIso_of_components _
  haveI : IsIso (PcS.ι.map (flatKFlatCochainPullbackEpsilon R S φ)) := key
  exact isIso_of_fully_faithful PcS.ι _

/-- Every tensor comparison map of the flat-term K-flat cochain pullback is an isomorphism. -/
private theorem flatKFlatCochainPullbackMuIsIso
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    let F := flatKFlatCochainPullback R S φ
    ∀ X Y : PcR.FullSubcategory, IsIso (flatKFlatCochainPullbackMu R S φ X Y) := by
  intro PcR PcS F
  have : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  have : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  letI : (modulePullback R S φ).Additive := flatKFlatCochainPullbackMuCommAdditiveAux R S φ
  have hmu : ∀ (A B : PcR.FullSubcategory) (m : ℤ),
      (flatKFlatCochainPullbackMu R S φ A B).hom.f m = flatKFlatCochainPullbackMuApp R S φ A B m :=
    by
      intro A B m
      erw [flatKFlatCochainPullbackMu_eq]
      rfl
  have hFm : ∀ {A B : PcR.FullSubcategory} (g : A ⟶ B) (m : ℤ),
      (F.map g).hom.f m = (modulePullback R S φ).map (g.hom.f m) := fun _ _ => rfl
  intro X Y
  haveI : Limits.PreservesColimitsOfSize.{0, 0} (modulePullback R S φ) :=
    (modulePullbackDirectImageAdjunction R S φ).leftAdjoint_preservesColimits
  have gen : ∀ (ZR : GradedObject (ℤ × ℤ) (SheafOfModules.{w} (ringCatSheaf R)))
      (ZS : GradedObject (ℤ × ℤ) (SheafOfModules.{w} (ringCatSheaf S))) (p : ℤ × ℤ → ℤ)
      [ZR.HasMap p] [ZS.HasMap p] (n : ℤ) (e : ∀ i, ZS i ≅ (modulePullback R S φ).obj (ZR i)),
      IsIso (ZS.descMapObj p (fun i h => (e i).hom ≫
        (modulePullback R S φ).map (ZR.ιMapObj p i n h))) := by
    intro ZR ZS p _ _ n e
    have hG := Limits.isColimitOfPreserves (modulePullback R S φ) (ZR.isColimitCofanMapObj p n)
    let E : Discrete.functor (ZS.mapObjFun p n) ≅
        Discrete.functor (ZR.mapObjFun p n) ⋙ modulePullback R S φ :=
      Discrete.natIso (fun i => e i.as.1)
    have hc := (Limits.IsColimit.precomposeHomEquiv E _).symm hG
    have heq : ZS.descMapObj p (fun i h => (e i).hom ≫
        (modulePullback R S φ).map (ZR.ιMapObj p i n h)) =
        (Limits.IsColimit.coconePointUniqueUpToIso (ZS.isColimitCofanMapObj p n) hc).hom := by
      apply GradedObject.mapObj_ext
      intro i hi
      rw [GradedObject.ι_descMapObj]
      exact (Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
        (ZS.isColimitCofanMapObj p n) hc ⟨⟨i, hi⟩⟩).symm
    rw [heq]
    exact Iso.isIso_hom _
  have comps : ∀ n, IsIso ((flatKFlatCochainPullbackMu R S φ X Y).hom.f n) := by
    intro n
    rw [hmu]
    simp only [flatKFlatCochainPullbackMuApp_eq]
    exact gen (fun i => X.obj.X i.1 ⊗ Y.obj.X i.2)
      (fun i => (modulePullback R S φ).obj (X.obj.X i.1) ⊗
        (modulePullback R S φ).obj (Y.obj.X i.2))
      (fun i => i.1 + i.2) n (fun i => asIso (Functor.LaxMonoidal.μ (modulePullback R S φ)
        (X.obj.X i.1) (Y.obj.X i.2)))
  have key : IsIso (flatKFlatCochainPullbackMu R S φ X Y).hom :=
    HomologicalComplex.Hom.isIso_of_components _
  haveI : IsIso (PcS.ι.map (flatKFlatCochainPullbackMu R S φ X Y)) := key
  exact isIso_of_fully_faithful PcS.ι _

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R), flatKFlatCochainPullbackEpsilon and flatKFlatCochainPullbackMu satisfy the lax monoidal functor naturality, associativity, and unitality laws and are isomorphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_lax_laws"]
theorem flatKFlatCochainPullbackLaxLaws
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    let F := flatKFlatCochainPullback R S φ
    (∀ {X Y : PcR.FullSubcategory} (f : X ⟶ Y) (X' : PcR.FullSubcategory),
      F.map f ▷ F.obj X' ≫ flatKFlatCochainPullbackMu R S φ Y X' =
        flatKFlatCochainPullbackMu R S φ X X' ≫ F.map (f ▷ X')) ∧
    (∀ {X Y : PcR.FullSubcategory} (X' : PcR.FullSubcategory) (f : X ⟶ Y),
      F.obj X' ◁ F.map f ≫ flatKFlatCochainPullbackMu R S φ X' Y =
        flatKFlatCochainPullbackMu R S φ X' X ≫ F.map (X' ◁ f)) ∧
    (∀ X Y Z : PcR.FullSubcategory,
      flatKFlatCochainPullbackMu R S φ X Y ▷ F.obj Z ≫
        flatKFlatCochainPullbackMu R S φ (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        F.obj X ◁ flatKFlatCochainPullbackMu R S φ Y Z ≫
        flatKFlatCochainPullbackMu R S φ X (Y ⊗ Z)) ∧
    (∀ X : PcR.FullSubcategory,
      (λ_ (F.obj X)).hom =
        flatKFlatCochainPullbackEpsilon R S φ ▷ F.obj X ≫
          flatKFlatCochainPullbackMu R S φ (𝟙_ PcR.FullSubcategory) X ≫
          F.map (λ_ X).hom) ∧
    (∀ X : PcR.FullSubcategory,
      (ρ_ (F.obj X)).hom =
        F.obj X ◁ flatKFlatCochainPullbackEpsilon R S φ ≫
          flatKFlatCochainPullbackMu R S φ X (𝟙_ PcR.FullSubcategory) ≫
          F.map (ρ_ X).hom) ∧
    IsIso (flatKFlatCochainPullbackEpsilon R S φ) ∧
    (∀ X Y : PcR.FullSubcategory, IsIso (flatKFlatCochainPullbackMu R S φ X Y)) := by
  intro PcR PcS F
  exact ⟨flatKFlatCochainPullbackLaxNatLeft R S φ, flatKFlatCochainPullbackLaxNatRight R S φ, flatKFlatCochainPullbackLaxAssoc R S φ, flatKFlatCochainPullbackLaxLeftUnit R S φ, flatKFlatCochainPullbackLaxRightUnit R S φ, flatKFlatCochainPullbackEpsilonIsIso R S φ, flatKFlatCochainPullbackMuIsIso R S φ⟩

end CategoryTheory.Sheaf
