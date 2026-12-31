module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_obstruction_amplitude_of_universal_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_two_term_free_refinement
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w d

/-- Restriction of a finite locally free module over the slice of a site at `B` along the
composition with an isomorphism `A ≅ B` is finite locally free over the slice at `A`. -/
theorem overMap_isFiniteLocallyFree_of_iso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) AddCommGrpCat.{w}]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J RingCat.{w}) {A B : C} (γ : A ≅ B)
    (M : SheafOfModules.{w} (R.over B))
    (hM : SheafOfModules.isFiniteLocallyFree (R.over B) M) :
    SheafOfModules.isFiniteLocallyFree (R.over A)
      ((SheafOfModules.overMap.{w} R γ.hom).obj M) := by
  classical
  let e : Over A ≌ Over B := Over.mapIso γ
  haveI : e.functor.IsContinuous (J.over A) (J.over B) := by
    change (Over.map γ.hom).IsContinuous (J.over A) (J.over B)
    infer_instance
  haveI : e.inverse.IsContinuous (J.over B) (J.over A) := by
    change (Over.map γ.inv).IsContinuous (J.over B) (J.over A)
    infer_instance
  let φ : R.over A ⟶
      (e.functor.sheafPushforwardContinuous RingCat.{w}
        (J.over A) (J.over B)).obj (R.over B) :=
    (Sheaf.pushforwardOverMapIso R γ.hom).inv
  haveI : IsIso φ := by
    dsimp [φ]
    exact Iso.isIso_inv (Sheaf.pushforwardOverMapIso R γ.hom)
  have h := isFiniteLocallyFree_pushforward_of_siteEquiv
    (C := Over B) (D := Over A) (J := J.over B) (K := J.over A)
    (R := R.over B) (S := R.over A)
    e φ M hM
  exact h

/-- Transport a bounded finite locally free presentation of an object in a derived category
of modules on a site along an isomorphism of objects of the site. -/
theorem presentation_transport_of_iso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) AddCommGrpCat.{u}]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J RingCat.{u}) {A B : C} (γ : A ≅ B)
    [HasDerivedCategory.{d} (SheafOfModules.{u} R)]
    [HasDerivedCategory.{d} (SheafOfModules.{u} (R.over A))]
    [HasDerivedCategory.{d} (SheafOfModules.{u} (R.over B))]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} R A)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} R A)]
    [(SheafOfModules.overFunctor.{u} R A).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} R B)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} R B)]
    [(SheafOfModules.overFunctor.{u} R B).Additive]
    [(SheafOfModules.overMap.{u} R γ.hom).Additive]
    [PreservesFiniteLimits (SheafOfModules.overMap.{u} R γ.hom)]
    [PreservesFiniteColimits (SheafOfModules.overMap.{u} R γ.hom)]
    (Z : DerivedCategory.{d} (SheafOfModules.{u} R))
    {a b : ℤ} (E : CochainComplex (SheafOfModules.{u} (R.over B)) ℤ)
    (hb : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n))
    (hf : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree (R.over B) (E.X n))
    (e : (SheafOfModules.overFunctor.{u} R B).mapDerivedCategory.obj Z ≅
      DerivedCategory.Q.obj E) :
    ∃ (E' : CochainComplex (SheafOfModules.{u} (R.over A)) ℤ),
      (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E'.X n)) ∧
      (∀ n : ℤ, a ≤ n → n ≤ b →
        SheafOfModules.isFiniteLocallyFree (R.over A) (E'.X n)) ∧
      Nonempty ((SheafOfModules.overFunctor.{u} R A).mapDerivedCategory.obj Z ≅
        DerivedCategory.Q.obj E') := by
  classical
  let E' : CochainComplex (SheafOfModules.{u} (R.over A)) ℤ :=
    ((SheafOfModules.overMap.{u} R γ.hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj E
  refine ⟨E', ?_, ?_, ?_⟩
  · intro n hn
    exact (SheafOfModules.overMap.{u} R γ.hom).map_isZero (hb n hn)
  · intro n hna hnb
    exact overMap_isFiniteLocallyFree_of_iso R γ (E.X n) (hf n hna hnb)
  · exact HodgeAtoms.derived_comp_representative
      (SheafOfModules.overFunctor.{u} R B)
      (SheafOfModules.overMap.{u} R γ.hom)
      (SheafOfModules.overFunctor.{u} R A)
      (SheafOfModules.overFunctorMap R γ.hom) Z E e

/-- Transport a bounded finite locally free presentation along an isomorphism of slice objects,
stated with the chosen localization lift on both slices. -/
theorem presentation_transport_of_iso_lift
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) AddCommGrpCat.{u}]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J RingCat.{u}) {A B : C} (γ : A ≅ B)
    [hder0 : HasDerivedCategory.{d} (SheafOfModules.{u} R)]
    [hderA : HasDerivedCategory.{d} (SheafOfModules.{u} (R.over A))]
    [hderB : HasDerivedCategory.{d} (SheafOfModules.{u} (R.over B))]
    (Z : DerivedCategory.{d} (SheafOfModules.{u} R))
    (hInvA : (HomologicalComplex.quasiIso (SheafOfModules.{u} R)
        (ComplexShape.up ℤ)).IsInvertedBy
      (((SheafOfModules.overFunctor.{u} R A).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙
        @DerivedCategory.Q (SheafOfModules.{u} (R.over A)) _ _ hderA))
    (hInvB : (HomologicalComplex.quasiIso (SheafOfModules.{u} R)
        (ComplexShape.up ℤ)).IsInvertedBy
      (((SheafOfModules.overFunctor.{u} R B).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙
        @DerivedCategory.Q (SheafOfModules.{u} (R.over B)) _ _ hderB))
    {a b : ℤ} (E : CochainComplex (SheafOfModules.{u} (R.over B)) ℤ)
    (hb : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n))
    (hf : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree (R.over B) (E.X n))
    (e : (Localization.lift
        (((SheafOfModules.overFunctor.{u} R B).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙
          @DerivedCategory.Q (SheafOfModules.{u} (R.over B)) _ _ hderB)
        hInvB
        (@DerivedCategory.Q (SheafOfModules.{u} R) _ _ hder0)).obj Z ≅
      (@DerivedCategory.Q (SheafOfModules.{u} (R.over B)) _ _ hderB).obj E) :
    ∃ (E' : CochainComplex (SheafOfModules.{u} (R.over A)) ℤ),
      (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E'.X n)) ∧
      (∀ n : ℤ, a ≤ n → n ≤ b →
        SheafOfModules.isFiniteLocallyFree (R.over A) (E'.X n)) ∧
      Nonempty ((Localization.lift
          (((SheafOfModules.overFunctor.{u} R A).mapHomologicalComplex
            (ComplexShape.up ℤ)) ⋙
            @DerivedCategory.Q (SheafOfModules.{u} (R.over A)) _ _ hderA)
          hInvA
          (@DerivedCategory.Q (SheafOfModules.{u} R) _ _ hder0)).obj Z ≅
        (@DerivedCategory.Q (SheafOfModules.{u} (R.over A)) _ _ hderA).obj E') := by
  classical
  haveI : PreservesFiniteLimits (SheafOfModules.overFunctor.{u} R A) :=
    (HodgeAtoms.Stack.sliceModuleRestriction_exact R A).1.1
  haveI : PreservesFiniteColimits (SheafOfModules.overFunctor.{u} R A) :=
    (HodgeAtoms.Stack.sliceModuleRestriction_exact R A).1.2
  haveI : (SheafOfModules.overFunctor.{u} R A).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  haveI : PreservesFiniteLimits (SheafOfModules.overFunctor.{u} R B) :=
    (HodgeAtoms.Stack.sliceModuleRestriction_exact R B).1.1
  haveI : PreservesFiniteColimits (SheafOfModules.overFunctor.{u} R B) :=
    (HodgeAtoms.Stack.sliceModuleRestriction_exact R B).1.2
  haveI : (SheafOfModules.overFunctor.{u} R B).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  have hExact := (HodgeAtoms.Stack.sliceModuleRestriction_exact R B).2 γ.hom
  letI : PreservesFiniteLimits (SheafOfModules.overMap.{u} R γ.hom) := hExact.1
  letI : PreservesFiniteColimits (SheafOfModules.overMap.{u} R γ.hom) := hExact.2
  haveI : (SheafOfModules.overMap.{u} R γ.hom).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  let FA := SheafOfModules.overFunctor.{u} R A
  let FB := SheafOfModules.overFunctor.{u} R B
  let Q0 := @DerivedCategory.Q (SheafOfModules.{u} R) _ _ hder0
  let QA := @DerivedCategory.Q (SheafOfModules.{u} (R.over A)) _ _ hderA
  let QB := @DerivedCategory.Q (SheafOfModules.{u} (R.over B)) _ _ hderB
  let LA := Localization.lift
    ((FA.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ QA) hInvA Q0
  let LB := Localization.lift
    ((FB.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ QB) hInvB Q0
  have hMapB : FB.mapDerivedCategory.obj Z ≅ LB.obj Z := by
    let K := Q0.objPreimage Z
    let hK := Q0.objObjPreimageIso Z
    calc
      FB.mapDerivedCategory.obj Z
          ≅ FB.mapDerivedCategory.obj (Q0.obj K) :=
            FB.mapDerivedCategory.mapIso hK.symm
      _ ≅ QB.obj ((FB.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
            (Functor.mapDerivedCategoryFactors (F := FB)).app K
      _ ≅ LB.obj (Q0.obj K) :=
            ((Localization.fac
              ((FB.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ QB) hInvB Q0).app K).symm
      _ ≅ LB.obj Z := LB.mapIso hK
  have eMap : FB.mapDerivedCategory.obj Z ≅ QB.obj E := hMapB ≪≫ e
  obtain ⟨E', hb', hf', ⟨e'⟩⟩ :=
    presentation_transport_of_iso (R := R) γ Z E hb hf eMap
  refine ⟨E', hb', hf', ⟨?_⟩⟩
  have hMapA : FA.mapDerivedCategory.obj Z ≅ LA.obj Z := by
    let K := Q0.objPreimage Z
    let hK := Q0.objObjPreimageIso Z
    calc
      FA.mapDerivedCategory.obj Z
          ≅ FA.mapDerivedCategory.obj (Q0.obj K) :=
            FA.mapDerivedCategory.mapIso hK.symm
      _ ≅ QA.obj ((FA.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
            (Functor.mapDerivedCategoryFactors (F := FA)).app K
      _ ≅ LA.obj (Q0.obj K) :=
            ((Localization.fac
              ((FA.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ QA) hInvA Q0).app K).symm
      _ ≅ LA.obj Z := LA.mapIso hK
  exact hMapA.symm ≪≫ e'


end HodgeAtoms.Stack
