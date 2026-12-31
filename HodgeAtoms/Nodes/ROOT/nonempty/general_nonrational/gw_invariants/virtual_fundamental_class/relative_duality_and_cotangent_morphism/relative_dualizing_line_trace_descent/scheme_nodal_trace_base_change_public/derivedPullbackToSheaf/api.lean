module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedInverseImage
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedInverseImage

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The functor forgetting the module structure is the derived-category functor induced by the
forgetful functor on sheaves of modules. -/
theorem derivedToSheaf_eq (P : Scheme.{u}) :
    derivedToSheaf P =
      (SheafOfModules.toSheaf P.ringCatSheaf).mapDerivedCategory := by
  rfl

/-- On a module placed in one degree, forgetting the module structure is the single-degree
comparison of the forgetful functor. -/
theorem derivedToSheafSingle_eq (P : Scheme.{u}) (j : ℤ) :
    derivedToSheafSingle P j =
      Eq.mp
        (show
          (DerivedCategory.singleFunctor (SheafOfModules P.ringCatSheaf) j ⋙
              (SheafOfModules.toSheaf P.ringCatSheaf).mapDerivedCategory ≅
            SheafOfModules.toSheaf P.ringCatSheaf ⋙
              DerivedCategory.singleFunctor
                (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) j) =
          (DerivedCategory.singleFunctor P.Modules j ⋙ derivedToSheaf P ≅
            SheafOfModules.toSheaf P.ringCatSheaf ⋙
              DerivedCategory.singleFunctor
                (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) j) from by
          dsimp only [AlgebraicGeometry.Scheme.Modules]
          rw [derivedToSheaf_eq P]
          rfl)
        ((SheafOfModules.toSheaf P.ringCatSheaf).mapDerivedCategorySingleFunctor j) := by
  rfl

/-- The inverse image functor on abelian sheaves is the derived-category functor induced by sheaf
pullback. -/
theorem derivedInverseImage_eq {P P' : Scheme.{u}} (h : P' ⟶ P) :
    derivedInverseImage h =
      ((Opens.map h.base).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology P) (Opens.grothendieckTopology P')).mapDerivedCategory := by
  rfl

/-- On an abelian sheaf placed in one degree, the inverse image is the single-degree comparison of
sheaf pullback. -/
theorem derivedInverseImageSingle_eq {P P' : Scheme.{u}} (h : P' ⟶ P) (j : ℤ) :
    derivedInverseImageSingle h j =
      Eq.mp
        (show
          (DerivedCategory.singleFunctor
                (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) j ⋙
              ((Opens.map h.base).sheafPullback AddCommGrpCat.{u}
                (Opens.grothendieckTopology P)
                (Opens.grothendieckTopology P')).mapDerivedCategory ≅
            (Opens.map h.base).sheafPullback AddCommGrpCat.{u}
                (Opens.grothendieckTopology P)
                (Opens.grothendieckTopology P') ⋙
              DerivedCategory.singleFunctor
                (Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u}) j) =
          (DerivedCategory.singleFunctor
                (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) j ⋙
              derivedInverseImage h ≅
            (Opens.map h.base).sheafPullback AddCommGrpCat.{u}
                (Opens.grothendieckTopology P)
                (Opens.grothendieckTopology P') ⋙
              DerivedCategory.singleFunctor
                (Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u}) j) from by
          rw [derivedInverseImage_eq h])
        (((Opens.map h.base).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology P)
          (Opens.grothendieckTopology P')).mapDerivedCategorySingleFunctor j) := by
  rfl

/-- The forgetful functor from modules on a scheme to sheaves of abelian groups. -/
noncomputable abbrev toSheafForget (P : Scheme.{u}) :
    P.Modules ⥤ Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf P.ringCatSheaf

instance toSheafForget_additive (P : Scheme.{u}) : (toSheafForget P).Additive := by
  dsimp only [toSheafForget]
  exact SheafOfModules.instAdditiveSheafAddCommGrpCatToSheaf P.ringCatSheaf

instance toSheafForget_preservesFiniteLimits (P : Scheme.{u}) :
    Limits.PreservesFiniteLimits (toSheafForget P) := by
  dsimp only [toSheafForget]
  exact SheafOfModules.instPreservesFiniteLimitsSheafAddCommGrpCatToSheaf P.ringCatSheaf

instance toSheafForget_preservesFiniteColimits (P : Scheme.{u}) :
    Limits.PreservesFiniteColimits (toSheafForget P) := by
  dsimp only [toSheafForget]
  exact TauCeti.SheafOfModules.preservesFiniteColimits_toSheaf (R := P.ringCatSheaf)

instance toSheafForget_preservesZeroMorphisms (P : Scheme.{u}) :
    (toSheafForget P).PreservesZeroMorphisms := by
  dsimp only [toSheafForget]
  haveI : (SheafOfModules.toSheaf P.ringCatSheaf).Additive :=
    SheafOfModules.instAdditiveSheafAddCommGrpCatToSheaf P.ringCatSheaf
  exact Functor.preservesZeroMorphisms_of_additive
    (SheafOfModules.toSheaf P.ringCatSheaf)

/-- The inverse-image functor on abelian sheaves along a morphism of schemes. -/
noncomputable abbrev sheafPullbackFun {P P' : Scheme.{u}} (h : P' ⟶ P) :
    Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u} :=
  (Opens.map h.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology P) (Opens.grothendieckTopology P')

instance sheafPullbackFun_additive {P P' : Scheme.{u}} (h : P' ⟶ P) :
    (sheafPullbackFun h).Additive := by
  dsimp only [sheafPullbackFun]
  infer_instance

instance sheafPullbackFun_preservesFiniteLimits {P P' : Scheme.{u}} (h : P' ⟶ P) :
    Limits.PreservesFiniteLimits (sheafPullbackFun h) := by
  dsimp only [sheafPullbackFun]
  infer_instance

instance sheafPullbackFun_preservesFiniteColimits {P P' : Scheme.{u}} (h : P' ⟶ P) :
    Limits.PreservesFiniteColimits (sheafPullbackFun h) := by
  dsimp only [sheafPullbackFun]
  infer_instance

instance sheafPullbackFun_preservesZeroMorphisms {P P' : Scheme.{u}} (h : P' ⟶ P) :
    (sheafPullbackFun h).PreservesZeroMorphisms := by
  dsimp only [sheafPullbackFun]
  infer_instance

/-- The factorization of the forgetful functor on derived categories through the
termwise forgetful functor on cochain complexes. -/
noncomputable def derivedToSheafFactor (P : Scheme.{u}) :
    DerivedCategory.Q (C := P.Modules) ⋙ derivedToSheaf P ≅
      (toSheafForget P).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q
          (C := Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) :=
  Functor.mapDerivedCategoryFactors (toSheafForget P)

/-- Naturality of the factorization of the forgetful functor. -/
theorem derivedToSheafFactor_hom_naturality (P : Scheme.{u})
    {X Y : CochainComplex P.Modules ℤ} (f : X ⟶ Y) :
    (derivedToSheaf P).map (DerivedCategory.Q.map f) ≫
        (derivedToSheafFactor P).hom.app Y =
      (derivedToSheafFactor P).hom.app X ≫
        (DerivedCategory.Q
          (C := Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})).map
          (((toSheafForget P).mapHomologicalComplex
            (ComplexShape.up ℤ)).map f) := by
  dsimp only [derivedToSheafFactor]
  exact (Functor.mapDerivedCategoryFactors_hom_naturality
    (F := toSheafForget P) f)

/-- The component formula for the single-degree forgetful functor. -/
theorem derivedToSheafSingle_hom_app (P : Scheme.{u}) (j : ℤ) (T : P.Modules) :
    (derivedToSheafSingle P j).hom.app T =
      (derivedToSheafFactor P).hom.app
          ((CochainComplex.singleFunctor P.Modules j).obj T) ≫
        (DerivedCategory.Q
          (C := Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})).map
          ((HomologicalComplex.singleMapHomologicalComplex
            (toSheafForget P)
            (ComplexShape.up ℤ) j).hom.app T) := by
  let F : P.Modules ⥤ Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u} :=
    toSheafForget P
  haveI : F.Additive := toSheafForget_additive P
  haveI : Limits.PreservesFiniteLimits F := toSheafForget_preservesFiniteLimits P
  haveI : Limits.PreservesFiniteColimits F := toSheafForget_preservesFiniteColimits P
  change (F.mapDerivedCategorySingleFunctor j).hom.app T =
    (derivedToSheafFactor P).hom.app ((CochainComplex.singleFunctor P.Modules j).obj T) ≫
      (DerivedCategory.Q
        (C := Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) j).hom.app T)
  dsimp only [derivedToSheafFactor]
  rw [Functor.mapDerivedCategorySingleFunctor_hom_app]
  simp only [DerivedCategory.singleFunctorIsoCompQ_hom_app,
    DerivedCategory.singleFunctorIsoCompQ_inv_app,
    Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id]
  rfl

/-- The factorization of the derived inverse image through the termwise pullback functor. -/
noncomputable def derivedInverseImageFactor {P P' : Scheme.{u}} (h : P' ⟶ P) :
    DerivedCategory.Q (C := Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) ⋙
        derivedInverseImage h ≅
      (sheafPullbackFun h).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q
          (C := Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u}) :=
  Functor.mapDerivedCategoryFactors (sheafPullbackFun h)

/-- Naturality of the factorization of the derived inverse image. -/
theorem derivedInverseImageFactor_hom_naturality {P P' : Scheme.{u}} (h : P' ⟶ P)
    {X Y : CochainComplex
      (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) ℤ} (f : X ⟶ Y) :
    (derivedInverseImage h).map
        ((DerivedCategory.Q
          (C := Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})).map f) ≫
        (derivedInverseImageFactor h).hom.app Y =
      (derivedInverseImageFactor h).hom.app X ≫
        (DerivedCategory.Q
          (C := Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u})).map
          (((sheafPullbackFun h).mapHomologicalComplex
              (ComplexShape.up ℤ)).map f) := by
  dsimp only [derivedInverseImageFactor]
  exact (Functor.mapDerivedCategoryFactors_hom_naturality
    (F := sheafPullbackFun h) f)

/-- The component formula for the single-degree derived inverse image. -/
theorem derivedInverseImageSingle_hom_app {P P' : Scheme.{u}} (h : P' ⟶ P) (j : ℤ)
    (X : Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) :
    (derivedInverseImageSingle h j).hom.app X =
      (derivedInverseImageFactor h).hom.app
          ((CochainComplex.singleFunctor
            (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) j).obj X) ≫
        (DerivedCategory.Q
          (C := Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u})).map
          ((HomologicalComplex.singleMapHomologicalComplex
            (sheafPullbackFun h)
            (ComplexShape.up ℤ) j).hom.app X) := by
  let F : Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u} :=
    sheafPullbackFun h
  haveI : F.Additive := sheafPullbackFun_additive h
  haveI : Limits.PreservesFiniteLimits F := sheafPullbackFun_preservesFiniteLimits h
  haveI : Limits.PreservesFiniteColimits F := sheafPullbackFun_preservesFiniteColimits h
  change (F.mapDerivedCategorySingleFunctor j).hom.app X =
    (derivedInverseImageFactor h).hom.app
        ((CochainComplex.singleFunctor
          (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) j).obj X) ≫
      (DerivedCategory.Q
        (C := Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u})).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) j).hom.app X)
  dsimp only [derivedInverseImageFactor]
  rw [Functor.mapDerivedCategorySingleFunctor_hom_app]
  simp only [DerivedCategory.singleFunctorIsoCompQ_hom_app,
    DerivedCategory.singleFunctorIsoCompQ_inv_app,
    Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id]
  rfl

end HodgeAtoms
