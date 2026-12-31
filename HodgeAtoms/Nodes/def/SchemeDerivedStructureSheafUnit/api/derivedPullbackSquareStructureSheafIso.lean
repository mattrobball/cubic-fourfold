module

public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
import all HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
import all HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

local instance apiPullbackHasLeftDerivedFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  (hasAbsoluteLeftDerivedPullback f).choose

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- The identifications of the derived pullback of the structure sheaf compose
along a composite of scheme morphisms. -/
theorem derivedPullbackStructureSheafIso_comp {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    (derivedPullbackComp a b).hom.app (derivedStructureSheaf C) ≫
        (derivedPullbackStructureSheafIso (a ≫ b)).hom =
      L[a].map (derivedPullbackStructureSheafIso b).hom ≫
        (derivedPullbackStructureSheafIso a).hom := by
  let unitA : A.Modules := SheafOfModules.unit A.ringCatSheaf
  let unitB : B.Modules := SheafOfModules.unit B.ringCatSheaf
  let unitC : C.Modules := SheafOfModules.unit C.ringCatSheaf
  let K := (CochainComplex.singleFunctor C.Modules 0).obj unitC
  have hfac :
      (derivedPullbackComp a b).hom.app (derivedStructureSheaf C) ≫
          α[a ≫ b].app K = (derivedPullbackCompComparison a b).app K := by
    change
      (Functor.leftDerivedNatTrans
        (LF' := L[b] ⋙ L[a]) (LF := L[a ≫ b])
        (α' := derivedPullbackCompComparison a b) (α := α[a ≫ b])
        (W := HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ))
        (τ := 𝟙 _)).app (DerivedCategory.Q.obj K) ≫ α[a ≫ b].app K =
      (derivedPullbackCompComparison a b).app K
    simpa only [NatTrans.id_app, Category.comp_id] using
      (Functor.leftDerivedNatTrans_app
        (LF' := L[b] ⋙ L[a]) (LF := L[a ≫ b])
        (α' := derivedPullbackCompComparison a b) (α := α[a ≫ b])
        (W := HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ))
        (τ := 𝟙 _) K)
  let compOnSingle :=
    (HomologicalComplex.singleMapHomologicalComplex (pullback (a ≫ b))
      (ComplexShape.up ℤ) 0).app (unitC) ≪≫
    (CochainComplex.singleFunctor A.Modules 0).mapIso (pullbackObjUnitIso (a ≫ b))
  have hfacQ := congrArg (fun t => t ≫ DerivedCategory.Q.map compOnSingle.hom) hfac
  have hfacQ' :
      (derivedPullbackComp a b).hom.app (derivedStructureSheaf C) ≫
          α[a ≫ b].app K ≫ DerivedCategory.Q.map compOnSingle.hom =
        (derivedPullbackCompComparison a b).app K ≫ DerivedCategory.Q.map compOnSingle.hom := by
    simpa only [K, Category.assoc] using hfacQ
  let singleB := (CochainComplex.singleFunctor B.Modules 0).obj
    (unitB)
  let pullbackSingleB :=
    ((HomologicalComplex.single C.Modules (ComplexShape.up ℤ) 0 ⋙
      (pullback b).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (unitC))
  let singlePullbackIso :=
    (HomologicalComplex.singleMapHomologicalComplex (pullback b)
      (ComplexShape.up ℤ) 0).app (unitC) ≪≫
    (CochainComplex.singleFunctor B.Modules 0).mapIso (pullbackObjUnitIso b)
  have hNat :
      L[a].map (DerivedCategory.Q.map singlePullbackIso.hom) ≫ α[a].app singleB =
        α[a].app pullbackSingleB ≫
          DerivedCategory.Q.map ((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)
            |>.map singlePullbackIso.hom) :=
    (α[a]).naturality singlePullbackIso.hom
  have hNat' := hNat
  change L[a].map (DerivedCategory.Q.map
      (((HomologicalComplex.singleMapHomologicalComplex (pullback b)
          (ComplexShape.up ℤ) 0).app (unitC)).hom ≫
        ((CochainComplex.singleFunctor B.Modules 0).mapIso
          (pullbackObjUnitIso b)).hom)) ≫
        α[a].app ((CochainComplex.singleFunctor B.Modules 0).obj
          (unitB)) =
      α[a].app ((HomologicalComplex.single C.Modules (ComplexShape.up ℤ) 0 ⋙
          (pullback b).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (unitC)) ≫
        DerivedCategory.Q.map (((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (((HomologicalComplex.singleMapHomologicalComplex (pullback b)
              (ComplexShape.up ℤ) 0).app (unitC)).hom ≫
            ((CochainComplex.singleFunctor B.Modules 0).mapIso
              (pullbackObjUnitIso b)).hom)) at hNat'
  have hMap :
      L[a].map (α[b].app ((CochainComplex.singleFunctor C.Modules 0).obj
          (unitC)) ≫ DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pullback b)
            (ComplexShape.up ℤ) 0).app (unitC)).hom ≫
          ((CochainComplex.singleFunctor B.Modules 0).mapIso
            (pullbackObjUnitIso b)).hom)) =
        L[a].map (α[b].app ((CochainComplex.singleFunctor C.Modules 0).obj
          (unitC))) ≫
          L[a].map (DerivedCategory.Q.map
            (((HomologicalComplex.singleMapHomologicalComplex (pullback b)
                (ComplexShape.up ℤ) 0).app (unitC)).hom ≫
              ((CochainComplex.singleFunctor B.Modules 0).mapIso
                (pullbackObjUnitIso b)).hom)) :=
    (L[a]).map_comp _ _
  let singleOnA :=
    (HomologicalComplex.singleMapHomologicalComplex (pullback a)
      (ComplexShape.up ℤ) 0).app (unitB) ≪≫
    (CochainComplex.singleFunctor A.Modules 0).mapIso (pullbackObjUnitIso a)
  have hNatWithContext :
      L[a].map (α[b].app K) ≫
        (L[a].map (DerivedCategory.Q.map singlePullbackIso.hom) ≫
          α[a].app singleB ≫ DerivedCategory.Q.map singleOnA.hom) =
      L[a].map (α[b].app K) ≫
        (α[a].app pullbackSingleB ≫
          DerivedCategory.Q.map ((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)
            |>.map singlePullbackIso.hom) ≫ DerivedCategory.Q.map singleOnA.hom) := by
    simpa only [Category.assoc] using congrArg (fun t => L[a].map (α[b].app K) ≫
      (t ≫ DerivedCategory.Q.map singleOnA.hom)) hNat
  have hNatWithContext' := hNatWithContext
  change L[a].map (α[b].app K) ≫
      (L[a].map (DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pullback b)
            (ComplexShape.up ℤ) 0).app (unitC)).hom ≫
          ((CochainComplex.singleFunctor B.Modules 0).mapIso
            (pullbackObjUnitIso b)).hom)) ≫
        α[a].app ((CochainComplex.singleFunctor B.Modules 0).obj
          (unitB)) ≫
        DerivedCategory.Q.map
          (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
              (ComplexShape.up ℤ) 0).app (unitB)).hom ≫
            ((CochainComplex.singleFunctor A.Modules 0).mapIso
              (pullbackObjUnitIso a)).hom)) =
    L[a].map (α[b].app K) ≫
      (α[a].app ((HomologicalComplex.single C.Modules (ComplexShape.up ℤ) 0 ⋙
          (pullback b).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (unitC)) ≫
        DerivedCategory.Q.map (((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (((HomologicalComplex.singleMapHomologicalComplex (pullback b)
              (ComplexShape.up ℤ) 0).app (unitC)).hom ≫
            ((CochainComplex.singleFunctor B.Modules 0).mapIso
              (pullbackObjUnitIso b)).hom)) ≫
        DerivedCategory.Q.map
          (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
              (ComplexShape.up ℤ) 0).app (unitB)).hom ≫
            ((CochainComplex.singleFunctor A.Modules 0).mapIso
              (pullbackObjUnitIso a)).hom)) at hNatWithContext'
  have hunit :
      (pullbackComp a b).hom.app (MonoidalCategoryStruct.tensorUnit C.Modules) ≫
          (pullbackObjUnitIso (a ≫ b)).hom =
        (pullback a).map (pullbackObjUnitIso b).hom ≫
          (pullbackObjUnitIso a).hom := by
    calc
      (pullbackComp a b).hom.app (MonoidalCategoryStruct.tensorUnit C.Modules) ≫
          (pullbackObjUnitIso (a ≫ b)).hom =
        (pullbackComp a b).hom.app (MonoidalCategoryStruct.tensorUnit C.Modules) ≫
          ((pullbackComp a b).inv.app _ ≫ (pullback a).map
            (pullbackObjUnitIso b).hom ≫ (pullbackObjUnitIso a).hom) := by
              rw [← pullbackObjUnitIso_comp a b]
      _ = (pullback a).map (pullbackObjUnitIso b).hom ≫
          (pullbackObjUnitIso a).hom := by simp [Category.assoc]
  have hsingleB :
      ((HomologicalComplex.singleMapHomologicalComplex (pullback b)
        (ComplexShape.up ℤ) 0).hom.app (unitC)).f 0 =
        𝟙 ((pullback b).obj (unitC)) := by
    with_unfolding_all
      rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
      simp [HomologicalComplex.singleObjXSelf,
        HomologicalComplex.singleObjXIsoOfEq, HomologicalComplex.single_obj_X_self,
        eqToHom_map] <;> rfl
  have hsingleA :
      ((HomologicalComplex.singleMapHomologicalComplex (pullback a)
        (ComplexShape.up ℤ) 0).hom.app (unitB)).f 0 =
        𝟙 ((pullback a).obj (unitB)) := by
    with_unfolding_all
      rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
      simp [HomologicalComplex.singleObjXSelf,
        HomologicalComplex.singleObjXIsoOfEq, HomologicalComplex.single_obj_X_self,
        eqToHom_map] <;> rfl
  have hchain :
      (NatTrans.mapHomologicalComplex (pullbackComp a b).hom
        (ComplexShape.up ℤ)).app K ≫ compOnSingle.hom =
        ((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((HomologicalComplex.singleMapHomologicalComplex (pullback b)
              (ComplexShape.up ℤ) 0).app (unitC)).hom ≫
          ((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((CochainComplex.singleFunctor B.Modules 0).map
              (pullbackObjUnitIso b).hom) ≫
          ((HomologicalComplex.singleMapHomologicalComplex (pullback a)
            (ComplexShape.up ℤ) 0).app (unitB)).hom ≫
          ((CochainComplex.singleFunctor A.Modules 0).map
            (pullbackObjUnitIso a).hom) := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = 0
    · subst i
      have hK0 : K.X 0 = MonoidalCategoryStruct.tensorUnit C.Modules := by
        with_unfolding_all rfl
      have hSingleB0 :
          ((HomologicalComplex.single B.Modules (ComplexShape.up ℤ) 0).obj
            (MonoidalCategoryStruct.tensorUnit B.Modules)).X 0 =
              MonoidalCategoryStruct.tensorUnit B.Modules := by
        with_unfolding_all rfl
      have hSingleA0 :
          ((HomologicalComplex.single A.Modules (ComplexShape.up ℤ) 0).obj
            (MonoidalCategoryStruct.tensorUnit A.Modules)).X 0 =
              MonoidalCategoryStruct.tensorUnit A.Modules := by
        with_unfolding_all rfl
      convert hunit using 1
      · with_unfolding_all rfl
      · with_unfolding_all rfl
      · with_unfolding_all
          simp only [Iso.app, hsingleB, hsingleA,
          Functor.mapHomologicalComplex,
          HomologicalComplex.comp_f,
          CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self,
          HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
          HomologicalComplex.single_obj_X_self, eqToHom_map,
          eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
          Category.assoc,
          Functor.map_id, Category.comp_id, Functor.map_comp, hK0]
        with_unfolding_all
          change
            (pullback a).map (𝟙 ((pullback b).obj unitC)) ≫
              (pullback a).map (pullbackObjUnitIso b).hom ≫
                (pullback a).map (𝟙 unitB) ≫ 𝟙 ((pullback a).obj unitB) ≫
                  (pullbackObjUnitIso a).hom ≫ 𝟙 unitA =
              (pullback a).map (pullbackObjUnitIso b).hom ≫
                (pullbackObjUnitIso a).hom
        rw [(pullback a).map_id ((pullback b).obj unitC),
          (pullback a).map_id unitB]
        cat_disch
    · have hzC : Limits.IsZero (K.X i) := by
        dsimp [K]
        exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
          (unitC) i hi
      have hzB : Limits.IsZero ((pullback b).obj (K.X i)) :=
        Functor.map_isZero (pullback b) hzC
      have hzA : Limits.IsZero ((pullback a).obj ((pullback b).obj (K.X i))) :=
        Functor.map_isZero (pullback a) hzB
      exact hzA.eq_of_src
        (((NatTrans.mapHomologicalComplex (pullbackComp a b).hom
            (ComplexShape.up ℤ)).app K ≫ compOnSingle.hom).f i)
        ((((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((HomologicalComplex.singleMapHomologicalComplex (pullback b)
              (ComplexShape.up ℤ) 0).app (unitC)).hom ≫
          ((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((CochainComplex.singleFunctor B.Modules 0).map
              (pullbackObjUnitIso b).hom) ≫
          ((HomologicalComplex.singleMapHomologicalComplex (pullback a)
            (ComplexShape.up ℤ) 0).app (unitB)).hom ≫
          ((CochainComplex.singleFunctor A.Modules 0).map
            (pullbackObjUnitIso a).hom)).f i)
  have hchainQ := congrArg (fun φ => DerivedCategory.Q.map φ) hchain
  calc
    (derivedPullbackComp a b).hom.app (derivedStructureSheaf C) ≫
        (derivedPullbackStructureSheafIso (a ≫ b)).hom =
      (derivedPullbackComp a b).hom.app (derivedStructureSheaf C) ≫
        α[a ≫ b].app K ≫ DerivedCategory.Q.map compOnSingle.hom := by
          simp only [derivedStructureSheaf, derivedPullbackStructureSheafIso,
            Iso.trans_hom, asIso_hom, Functor.mapIso_hom, compOnSingle, K,
            Functor.map_comp, Category.assoc]
          rfl
    _ = (derivedPullbackCompComparison a b).app K ≫
        DerivedCategory.Q.map compOnSingle.hom := hfacQ'
    _ = L[a].map (derivedPullbackStructureSheafIso b).hom ≫
        (derivedPullbackStructureSheafIso a).hom := by
          simp only [derivedPullbackStructureSheafIso, Iso.trans_hom, asIso_hom,
            Functor.mapIso_hom]
          rw [hMap]
          simp only [Category.assoc]
          rw [hNatWithContext']
          simp [derivedPullbackCompComparison, Functor.mapHomologicalComplexCompIso,
            NatIso.mapHomologicalComplex,
            HomologicalComplex.singleMapHomologicalComplex_comp_hom_app,
            pullbackObjUnitIso_hom,
            pullbackObjUnitIso_comp, pullbackObjUnitIso_inv_comp, Category.assoc,
            hchain]
          repeat' rw [← DerivedCategory.Q.map_comp]
          rw [hchainQ]
          rw [pullbackObjUnitIso_hom, pullbackObjUnitIso_hom]
          rfl

/-- The derived pullback comparison for a commutative square is compatible with
its canonical identifications of structure sheaves. -/
@[blueprint "derived_pullback_square_structure_sheaf_iso"]
theorem derivedPullbackSquareStructureSheafIso {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X)
    (comm : CommSq g' f' f g) :
    (derivedPullbackSquareIso f f' g g' comm).inv.app (derivedStructureSheaf Y) ≫
        L[f'].map (derivedPullbackStructureSheafIso g).hom ≫
          (derivedPullbackStructureSheafIso f').hom =
      L[g'].map (derivedPullbackStructureSheafIso f).hom ≫
        (derivedPullbackStructureSheafIso g').hom := by
  have hcomp {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :=
    derivedPullbackStructureSheafIso_comp a b
  have hEq {p q : X' ⟶ Y} (h : p = q) :
      eqToHom (congrArg (fun k => (L[k]).obj (derivedStructureSheaf Y)) h) ≫
          (derivedPullbackStructureSheafIso q).hom =
        (derivedPullbackStructureSheafIso p).hom := by
    cases h
    simp
  simp [derivedPullbackSquareIso, ← hcomp, Category.assoc]
  exact hEq comm.w

end AlgebraicGeometry.Scheme.Modules
