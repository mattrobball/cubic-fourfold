module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith

import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.CategoryTheory.Shift.SingleFunctors
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Triangulated.Rotate
import Mathlib.CategoryTheory.Triangulated.Functor
import StacksFrontier.Algebra.Homology.MappingConeDegreewiseIso
import StacksFrontier.Algebra.Homology.DoubleMappingCone

namespace HodgeAtoms.Stack

universe w

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated
  HomologicalComplex

/-- For an abelian category `E` with a derived category and a morphism `d : M ⟶ G` in `E`,
there are maps from `G` in degree `0` to the two-term complex of `d` in degrees `-1` and `0`
and back, forming the canonical distinguished triangle `G ⟶ d[-1,0] ⟶ M⟦1⟧`. This is the
form in which the two-term conormal triangle is used for the chart comparison. -/
public theorem exists_isTwoTermConormalTriangleWith {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M G : E} (d : M ⟶ G) :
    ∃ (ι : (DerivedCategory.singleFunctor E 0).obj G ⟶
        DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)))
      (π : DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)) ⟶
        ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧),
      isTwoTermConormalTriangleWith d
        (Triangle.mk ι π (((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧'))
        (Iso.refl _) (Iso.refl _) (Iso.refl _) := by
  classical
  let hr : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  have hd0 : (-1 : ℤ) ≠ 0 := by decide
  -- The chain-level inclusion of `G` in degree `0` into the two-term complex.
  let ι₀ : (CochainComplex.singleFunctor E 0).obj G ⟶
      (cochainDoubleFunctor E (-1)).obj (Arrow.mk d) :=
    CochainComplex.mappingCone.inr ((CochainComplex.singleFunctor E 0).map d) ≫
      (Stacks.CochainComplex.doubleIsoMappingCone d hr).inv
  -- The chain-level projection onto `M` in degree `-1`.
  let π₀ : (cochainDoubleFunctor E (-1)).obj (Arrow.mk d) ⟶
      (CochainComplex.singleFunctor E (-1)).obj M :=
    HomologicalComplex.mkHomFromDouble hr hd0
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv 0 (by simp) (by simp)
  have hπ₀ : π₀.f (-1) = (HomologicalComplex.doubleXIso₀ d hr).hom ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv :=
    HomologicalComplex.mkHomFromDouble_f₀ hr hd0 _ _ _ _
  -- The shifted comparison between the single complexes, at the chain level.
  let δC : (CochainComplex.singleFunctor E (-1)).obj M ⟶
      ((CochainComplex.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧ :=
    ((CochainComplex.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).inv.app M
  have hδC : δC.f (-1) = (CochainComplex.shiftFunctorObjXIso
      ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj M) 1 (-1) 0 (by omega)).inv :=
    rfl
  -- The map `ι₀` is the inclusion of the degree `0` term, as demanded.
  have hι₀ : ι₀.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
      (HomologicalComplex.doubleXIso₁ d hr (by decide)).inv := by
    have hDTC : (Stacks.CochainComplex.doubleToMappingCone d hr).f 0 =
        (HomologicalComplex.doubleXIso₁ d hr (by decide)).hom ≫
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).inv ≫
            (CochainComplex.mappingCone.inr ((CochainComplex.singleFunctor E 0).map d)).f 0) := by
      change (HomologicalComplex.mkHomFromDouble hr hd0 _ _ _ _).f 0 = _
      exact HomologicalComplex.mkHomFromDouble_f₁ hr hd0 _ _ _ _
    have hcomp : (CochainComplex.mappingCone.inr
        ((CochainComplex.singleFunctor E 0).map d)).f 0 ≫
        (Stacks.CochainComplex.doubleIsoMappingCone d hr).inv.f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
          (HomologicalComplex.doubleXIso₁ d hr (by decide)).inv := by
      have e : (CochainComplex.mappingCone.inr
          ((CochainComplex.singleFunctor E 0).map d)).f 0 =
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
            (HomologicalComplex.doubleXIso₁ d hr (by decide)).inv) ≫
              (Stacks.CochainComplex.doubleToMappingCone d hr).f 0 := by
        rw [hDTC]
        simp [Category.assoc]
      have hDI : (Stacks.CochainComplex.doubleIsoMappingCone d hr).hom ≫
          (Stacks.CochainComplex.doubleIsoMappingCone d hr).inv = 𝟙 _ :=
        Iso.hom_inv_id _
      have hDI₀ := congrArg (HomologicalComplex.Hom.f · 0) hDI
      rw [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hDI₀
      change (Stacks.CochainComplex.doubleToMappingCone d hr).f 0 ≫
          (Stacks.CochainComplex.doubleIsoMappingCone d hr).inv.f 0 = 𝟙 _ at hDI₀
      rw [e, Category.assoc, hDI₀]
      exact Category.comp_id _
    show (CochainComplex.mappingCone.inr ((CochainComplex.singleFunctor E 0).map d)).f 0 ≫
        (Stacks.CochainComplex.doubleIsoMappingCone d hr).inv.f 0 = _
    exact hcomp
  -- The chain-level map `π₀ ≫ δC` is minus the third map of the cone triangle.
  have hkey : π₀ ≫ δC = -(Stacks.CochainComplex.doubleToMappingCone d hr ≫
      (CochainComplex.mappingCone.triangle
        ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)).mor₃) := by
    ext i
    by_cases h : i = -1
    · subst h
      have hDTC : (Stacks.CochainComplex.doubleToMappingCone d hr).f (-1) =
          (HomologicalComplex.doubleXIso₀ d hr).hom ≫
            ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫
              (CochainComplex.mappingCone.inl
                ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)).v 0 (-1)
                  (by omega)) := by
        change (HomologicalComplex.mkHomFromDouble hr hd0 _ _ _ _).f (-1) = _
        exact HomologicalComplex.mkHomFromDouble_f₀ hr hd0 _ _ _ _
      have hKV : (CochainComplex.mappingCone.inl
          ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)).v 0 (-1) (by omega) ≫
          (CochainComplex.mappingCone.triangle _).mor₃.f (-1) =
            -(CochainComplex.shiftFunctorObjXIso
              ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj M) 1 (-1) 0
                (by omega)).inv :=
        CochainComplex.mappingCone.inl_v_triangle_mor₃_f _ _ _ (by omega)
      have hIJ : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv =
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv := rfl
      show π₀.f (-1) ≫ δC.f (-1) =
        -((Stacks.CochainComplex.doubleToMappingCone d hr).f (-1) ≫
          (CochainComplex.mappingCone.triangle _).mor₃.f (-1))
      rw [hπ₀, hDTC]
      simp only [Category.assoc]
      rw [hKV, hδC, hIJ]
      simp only [Preadditive.comp_neg, neg_neg]
      rw [← Category.assoc]
      rfl
    · have hz : IsZero ((((CochainComplex.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧).X i) := by
        rw [CochainComplex.shiftFunctor_obj_X']
        exact isZero_single_obj_X (ComplexShape.up ℤ) 0 M (i + 1) (by omega)
      exact hz.eq_of_tgt _ _
  -- The shift of the postcomposed single functor is the image of the shift.
  have hrw : (((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M).hom =
      DerivedCategory.Q.map δC ≫
        (DerivedCategory.Q.commShiftIso 1).hom.app
          ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj M) := by
    rw [show (((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M).hom =
        (((CochainComplex.singleFunctors E).postcomp DerivedCategory.Q).shiftIso 1 (-1) 0
          (by simp)).inv.app M from rfl]
    exact CategoryTheory.SingleFunctors.postcomp_shiftIso_inv_app _ _ _ _ _ _ _
  have hQmapHom : (DerivedCategory.Q.mapIso
      (Stacks.CochainComplex.doubleIsoMappingCone d hr)).hom =
      DerivedCategory.Q.map (Stacks.CochainComplex.doubleToMappingCone d hr) := rfl
  have hQmapInv : (DerivedCategory.Q.mapIso
      (Stacks.CochainComplex.doubleIsoMappingCone d hr)).inv =
      DerivedCategory.Q.map (Stacks.CochainComplex.doubleIsoMappingCone d hr).inv := rfl
  -- The distinguished triangle in the stacks library.
  have hS : Triangle.mk ((DerivedCategory.singleFunctor E 0).map d)
      (Stacks.CochainComplex.doubleInclQ d hr) (Stacks.CochainComplex.doubleProjQ d hr) ∈
        distTriang (DerivedCategory.{w} E) :=
    Stacks.CochainComplex.doubleTriangleQ_distinguished d hr
  have hR : (Triangle.mk ((DerivedCategory.singleFunctor E 0).map d)
      (Stacks.CochainComplex.doubleInclQ d hr) (Stacks.CochainComplex.doubleProjQ d hr)).rotate ∈
        distTriang (DerivedCategory.{w} E) :=
    rot_of_distTriang _ hS
  -- The two maps as maps of derived objects.
  have hIncl : Stacks.CochainComplex.doubleInclQ d hr =
      (DerivedCategory.singleFunctorIsoCompQ E 0).hom.app G ≫ DerivedCategory.Q.map ι₀ := by
    rw [show Stacks.CochainComplex.doubleInclQ d hr =
        DerivedCategory.Q.map (CochainComplex.mappingCone.inr
          ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)) ≫
          (DerivedCategory.Q.mapIso (Stacks.CochainComplex.doubleIsoMappingCone d hr)).inv
      from rfl,
      show DerivedCategory.Q.map (CochainComplex.mappingCone.inr
          ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)) ≫
          (DerivedCategory.Q.mapIso (Stacks.CochainComplex.doubleIsoMappingCone d hr)).inv =
        DerivedCategory.Q.map (CochainComplex.mappingCone.inr
          ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d) ≫
            (Stacks.CochainComplex.doubleIsoMappingCone d hr).inv) from by
          rw [hQmapInv, ← Functor.map_comp]]
    rw [show (DerivedCategory.singleFunctorIsoCompQ E 0) = Iso.refl _ from rfl,
      Iso.refl_hom, NatTrans.id_app, Category.id_comp]
    rfl
  have hProj : DerivedCategory.Q.map π₀ ≫
      ((DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M ≪≫
        ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M).hom =
        -Stacks.CochainComplex.doubleProjQ d hr := by
    have hF : ((DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M).hom = 𝟙 _ := rfl
    have hmapneg : DerivedCategory.Q.map (-(Stacks.CochainComplex.doubleToMappingCone d hr ≫
        (CochainComplex.mappingCone.triangle
          ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)).mor₃)) =
        -DerivedCategory.Q.map (Stacks.CochainComplex.doubleToMappingCone d hr ≫
          (CochainComplex.mappingCone.triangle
            ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)).mor₃) := by
      have hmap2 : DerivedCategory.Q.map (-(Stacks.CochainComplex.doubleToMappingCone d hr ≫
          (CochainComplex.mappingCone.triangle
            ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)).mor₃)) +
          DerivedCategory.Q.map (Stacks.CochainComplex.doubleToMappingCone d hr ≫
            (CochainComplex.mappingCone.triangle
              ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)).mor₃) = 0 := by
        rw [← Functor.map_add, neg_add_cancel, Functor.map_zero]
      exact (add_eq_zero_iff_eq_neg).mp hmap2
    have hpos : DerivedCategory.Q.map (Stacks.CochainComplex.doubleToMappingCone d hr ≫
        (CochainComplex.mappingCone.triangle
          ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)).mor₃) ≫
        (DerivedCategory.Q.commShiftIso 1).hom.app ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj M) =
        Stacks.CochainComplex.doubleProjQ d hr := by
      rw [Functor.map_comp,
        show Stacks.CochainComplex.doubleProjQ d hr =
          (DerivedCategory.Q.mapIso (Stacks.CochainComplex.doubleIsoMappingCone d hr)).hom ≫
            (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle
              ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d))).mor₃ from rfl,
        hQmapHom]
      exact Category.assoc _ _ _
    have push : (-DerivedCategory.Q.map (Stacks.CochainComplex.doubleToMappingCone d hr ≫
        (CochainComplex.mappingCone.triangle
          ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)).mor₃)) ≫
        (DerivedCategory.Q.commShiftIso 1).hom.app ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj M) =
      -(DerivedCategory.Q.map (Stacks.CochainComplex.doubleToMappingCone d hr ≫
        (CochainComplex.mappingCone.triangle
          ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)).mor₃) ≫
        (DerivedCategory.Q.commShiftIso 1).hom.app ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj M)) :=
      Preadditive.neg_comp _ _
    have step : (DerivedCategory.Q.map (-(Stacks.CochainComplex.doubleToMappingCone d hr ≫
        (CochainComplex.mappingCone.triangle
          ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)).mor₃))) ≫
        (DerivedCategory.Q.commShiftIso 1).hom.app ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj M) =
      (-DerivedCategory.Q.map (Stacks.CochainComplex.doubleToMappingCone d hr ≫
        (CochainComplex.mappingCone.triangle
          ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).map d)).mor₃)) ≫
        (DerivedCategory.Q.commShiftIso 1).hom.app ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj M) :=
      congrArg (fun f => f ≫
        (DerivedCategory.Q.commShiftIso 1).hom.app ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj M)) hmapneg
    rw [Iso.trans_hom, hF, id_comp, hrw, ← Category.assoc, ← Functor.map_comp, hkey]
    exact step.trans (push.trans (congrArg Neg.neg hpos))
  -- The comparison isomorphism of triangles.
  have hcomm₁ : (Triangle.mk
        ((DerivedCategory.singleFunctorIsoCompQ E 0).hom.app G ≫ DerivedCategory.Q.map ι₀)
        (DerivedCategory.Q.map π₀ ≫
          ((DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M ≪≫
            ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M).hom)
        (((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧')).mor₁ ≫
        (Iso.refl _).hom =
      (Iso.refl _).hom ≫
        (Triangle.mk ((DerivedCategory.singleFunctor E 0).map d)
          (Stacks.CochainComplex.doubleInclQ d hr)
          (Stacks.CochainComplex.doubleProjQ d hr)).rotate.mor₁ := by
    simp only [Triangle.mk_mor₁, Triangle.rotate_mor₁, Triangle.mk_mor₂,
      Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact hIncl.symm
  have hcomm₂ : (Triangle.mk
        ((DerivedCategory.singleFunctorIsoCompQ E 0).hom.app G ≫ DerivedCategory.Q.map ι₀)
        (DerivedCategory.Q.map π₀ ≫
          ((DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M ≪≫
            ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M).hom)
        (((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧')).mor₂ ≫
        (-𝟙 _ : ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧ ⟶
          ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧) =
      (Iso.refl _).hom ≫
        (Triangle.mk ((DerivedCategory.singleFunctor E 0).map d)
          (Stacks.CochainComplex.doubleInclQ d hr)
          (Stacks.CochainComplex.doubleProjQ d hr)).rotate.mor₂ := by
    rw [Triangle.mk_mor₂, Preadditive.comp_neg,
      show (DerivedCategory.Q.map π₀ ≫
          ((DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M ≪≫
            ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M).hom) ≫
          𝟙 (((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧) =
        (DerivedCategory.Q.map π₀ ≫
          ((DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M ≪≫
            ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M).hom) from
        Category.comp_id _,
      show (Iso.refl _).hom = 𝟙 _ from rfl,
      Category.id_comp,
      Triangle.rotate_mor₂,
      Triangle.mk_mor₃,
      hProj]
    exact neg_neg _
  have hcomm₃ : (Triangle.mk
        ((DerivedCategory.singleFunctorIsoCompQ E 0).hom.app G ≫ DerivedCategory.Q.map ι₀)
        (DerivedCategory.Q.map π₀ ≫
          ((DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M ≪≫
            ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M).hom)
        (((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧')).mor₃ ≫
        (Iso.refl _).hom⟦(1 : ℤ)⟧' =
      (-𝟙 _ : ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧ ⟶
          ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧) ≫
        (Triangle.mk ((DerivedCategory.singleFunctor E 0).map d)
          (Stacks.CochainComplex.doubleInclQ d hr)
          (Stacks.CochainComplex.doubleProjQ d hr)).rotate.mor₃ := by
    rw [Triangle.mk_mor₃, show (Iso.refl _).hom = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
      Triangle.rotate_mor₃, Triangle.mk_mor₁, Preadditive.neg_comp, Category.id_comp,
      neg_neg]
    exact Category.comp_id _
  have htri : (Triangle.mk
        ((DerivedCategory.singleFunctorIsoCompQ E 0).hom.app G ≫ DerivedCategory.Q.map ι₀)
        (DerivedCategory.Q.map π₀ ≫
          ((DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M ≪≫
            ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M).hom)
        (((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧')) ∈
        distTriang (DerivedCategory.{w} E) := by
    have eiso : (Triangle.mk
          ((DerivedCategory.singleFunctorIsoCompQ E 0).hom.app G ≫ DerivedCategory.Q.map ι₀)
          (DerivedCategory.Q.map π₀ ≫
            ((DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M ≪≫
              ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M).hom)
          (((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧')) ≅
        (Triangle.mk ((DerivedCategory.singleFunctor E 0).map d)
          (Stacks.CochainComplex.doubleInclQ d hr)
          (Stacks.CochainComplex.doubleProjQ d hr)).rotate :=
      Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
        { hom := -𝟙 _, inv := -𝟙 _
          hom_inv_id := by simp [Preadditive.comp_neg, neg_neg]
          inv_hom_id := by simp [Preadditive.comp_neg, neg_neg] }
        hcomm₁ hcomm₂ hcomm₃
    exact isomorphic_distinguished _ hR _ eiso
  refine ⟨(DerivedCategory.singleFunctorIsoCompQ E 0).hom.app G ≫ DerivedCategory.Q.map ι₀,
    DerivedCategory.Q.map π₀ ≫
      ((DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M ≪≫
        ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M).hom,
    ?_⟩
  have units {X Y Z : DerivedCategory.{w} E} (f : X ⟶ Y) (g : Y ⟶ Z) :
      f ≫ g = 𝟙 X ≫ f ≫ g ≫ 𝟙 Z := by rw [Category.id_comp, Category.comp_id]
  have shiftUnit {X Y : DerivedCategory.{w} E} (f : X ⟶ Y) :
      f⟦(1 : ℤ)⟧' = 𝟙 (X⟦(1 : ℤ)⟧) ≫ f⟦(1 : ℤ)⟧' ≫ (𝟙 Y)⟦(1 : ℤ)⟧' := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  exact ⟨htri, ⟨ι₀, hι₀, units (DerivedCategory.singleFunctorIsoCompQ E 0 |>.hom.app G)
      (DerivedCategory.Q.map ι₀)⟩,
    ⟨π₀, hπ₀, units (DerivedCategory.Q.map π₀)
      ((DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M ≪≫
        ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M).hom⟩,
    shiftUnit ((DerivedCategory.singleFunctor E 0).map d)⟩

end HodgeAtoms.Stack
