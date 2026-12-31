module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_cone_smooth_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.changePoints
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalChangeSquare

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

set_option quotPrecheck false in
local notation "specOver" h:arg E:arg E':arg f:arg =>
  (show (Over.map h).obj ((relativeSpecSymmetricAlgebraAddGrp _).obj (op E')).X ⟶
      ((relativeSpecSymmetricAlgebraAddGrp _).obj (op E)).X from
    (Over.map h).map (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom) ≫
    relativeSpecSymmetricAlgebraPullbackFst h E)

variable {Base U V : Scheme.{0}}
  (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
  {q q' : AsSmall.{1} F.CoGrothendieck} (j : q' ⟶ q)
  (hq : (AsSmall.down.obj q).base.left = U) (hq' : (AsSmall.down.obj q').base.left = V)
  (h : V ⟶ U)
  {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
  (d : E ⟶ H) (d' : E' ⟶ H')
  (f : (Scheme.Modules.pullback h).obj E.obj ⟶ E'.obj)
  (k : (Scheme.Modules.pullback h).obj H.obj ⟶ H'.obj)

/-- The test scheme of a chart test over the smaller chart, read over the larger
chart through the map of chart schemes, is the image under that map of the test
scheme over the smaller chart. -/
theorem chartTests_obj_overMap (hj : (AsSmall.down.map j).base.left ≫ eqToHom hq = eqToHom hq' ≫ h) (T : Over q') :
    (normalSheafChartTests F q hq).obj ((Over.map j).obj T) =
      (Over.map h).obj ((normalSheafChartTests F q' hq').obj T) := by
  show Over.mk ((AsSmall.down.map (T.hom ≫ j)).base.left ≫ eqToHom hq) =
    Over.mk (((AsSmall.down.map T.hom).base.left ≫ eqToHom hq') ≫ h)
  congr 1
  rw [AsSmall.down.map_comp]
  change ((AsSmall.down.map T.hom).base ≫ (AsSmall.down.map j).base).left ≫ eqToHom hq = _
  rw [Over.comp_left, Category.assoc, hj, ← Category.assoc]

/-- The comparison of test schemes over a change of charts is the identity on
the underlying scheme. -/
theorem chartTests_obj_overMap_eqToHom_left (hj : (AsSmall.down.map j).base.left ≫ eqToHom hq = eqToHom hq' ≫ h) (T : Over q') :
    (eqToHom (chartTests_obj_overMap F j hq hq' h hj T)).left =
      𝟙 ((normalSheafChartTests F q hq).obj ((Over.map j).obj T)).left := by
  rw [Over.eqToHom_left]
  exact eqToHom_refl _ _

/-- A point of a relative spectrum over the smaller chart, transported to a
point over the larger chart along a map of quasi-coherent sheaves over the map
of charts: first map the test scheme over the chart map, then compose with the
map of spectra. -/
def chartChangePoint (hj : (AsSmall.down.map j).base.left ≫ eqToHom hq = eqToHom hq' ≫ h) {W : QuasicoherentSheaf U} {W' : QuasicoherentSheaf V}
    (g : (Scheme.Modules.pullback h).obj W.obj ⟶ W'.obj) (T : Over q')
    (x : (normalSheafChartTests F q' hq').obj T ⟶
      ((relativeSpecSymmetricAlgebraAddGrp V).obj (op W')).X) :
    (normalSheafChartTests F q hq).obj ((Over.map j).obj T) ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op W)).X :=
  eqToHom (chartTests_obj_overMap F j hq hq' h hj T) ≫
    ((Over.map h).map x ≫ specOver h W W' g)

/-- Transporting a point to the larger chart is natural in the test object. -/
theorem chartChangePoint_nat (hj : (AsSmall.down.map j).base.left ≫ eqToHom hq = eqToHom hq' ≫ h) {W : QuasicoherentSheaf U} {W' : QuasicoherentSheaf V}
    (g : (Scheme.Modules.pullback h).obj W.obj ⟶ W'.obj)
    {T₁ T₂ : Over q'} (φ : T₁ ⟶ T₂)
    (x : (normalSheafChartTests F q' hq').obj T₂ ⟶
      ((relativeSpecSymmetricAlgebraAddGrp V).obj (op W')).X) :
    chartChangePoint F j hq hq' h hj g T₁ ((normalSheafChartTests F q' hq').map φ ≫ x) =
      (normalSheafChartTests F q hq).map ((Over.map j).map φ) ≫
        chartChangePoint F j hq hq' h hj g T₂ x := by
  have hnat : eqToHom (chartTests_obj_overMap F j hq hq' h hj T₁) ≫
        (Over.map h).map ((normalSheafChartTests F q' hq').map φ) =
      (normalSheafChartTests F q hq).map ((Over.map j).map φ) ≫
        eqToHom (chartTests_obj_overMap F j hq hq' h hj T₂) := by
    apply Over.OverMorphism.ext
    show (eqToHom (chartTests_obj_overMap F j hq hq' h hj T₁)).left ≫
        ((normalSheafChartTests F q' hq').map φ).left =
      ((normalSheafChartTests F q hq).map ((Over.map j).map φ)).left ≫
        (eqToHom (chartTests_obj_overMap F j hq hq' h hj T₂)).left
    rw [chartTests_obj_overMap_eqToHom_left F j hq hq' h hj,
      chartTests_obj_overMap_eqToHom_left F j hq hq' h hj]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  show eqToHom (chartTests_obj_overMap F j hq hq' h hj T₁) ≫
      ((Over.map h).map ((normalSheafChartTests F q' hq').map φ ≫ x) ≫
        specOver h W W' g) =
    (normalSheafChartTests F q hq).map ((Over.map j).map φ) ≫
      (eqToHom (chartTests_obj_overMap F j hq hq' h hj T₂) ≫
        ((Over.map h).map x ≫ specOver h W W' g))
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (eqToHom (chartTests_obj_overMap F j hq hq' h hj T₁))
    ((Over.map h).map ((normalSheafChartTests F q' hq').map φ))
    ((Over.map h).map x ≫ specOver h W W' g), hnat, Category.assoc]

/-- Transporting a point to the larger chart preserves the multiplication of
points. -/
theorem chartChangePoint_mul (hj : (AsSmall.down.map j).base.left ≫ eqToHom hq = eqToHom hq' ≫ h) {W : QuasicoherentSheaf U} {W' : QuasicoherentSheaf V}
    (g : (Scheme.Modules.pullback h).obj W.obj ⟶ W'.obj) (T : Over q')
    (x y : (normalSheafChartTests F q' hq').obj T ⟶
      ((relativeSpecSymmetricAlgebraAddGrp V).obj (op W')).X) :
    letI := conormalTranslationGrpObjAdapter W'
    letI := conormalTranslationGrpObjAdapter W
    chartChangePoint F j hq hq' h hj g T (x * y) =
      chartChangePoint F j hq hq' h hj g T x * chartChangePoint F j hq hq' h hj g T y := by
  letI := conormalTranslationGrpObjAdapter W'
  letI := conormalTranslationGrpObjAdapter W
  show eqToHom (chartTests_obj_overMap F j hq hq' h hj T) ≫
      ((Over.map h).map (x * y) ≫ specOver h W W' g) =
    (eqToHom (chartTests_obj_overMap F j hq hq' h hj T) ≫
      ((Over.map h).map x ≫ specOver h W W' g)) *
      (eqToHom (chartTests_obj_overMap F j hq hq' h hj T) ≫
        ((Over.map h).map y ≫ specOver h W W' g))
  rw [conormalChange_point_mul]
  change _ ≫ (CartesianMonoidalCategory.lift _ _ ≫ MonObj.mul) =
    CartesianMonoidalCategory.lift _ _ ≫ MonObj.mul
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]

/-- The underlying scheme map of a transported point is the composite of the
underlying scheme map of the point with the map of spectra. -/
theorem chartChangePoint_left (hj : (AsSmall.down.map j).base.left ≫ eqToHom hq = eqToHom hq' ≫ h) {W : QuasicoherentSheaf U} {W' : QuasicoherentSheaf V}
    (g : (Scheme.Modules.pullback h).obj W.obj ⟶ W'.obj) (T : Over q')
    (x : (normalSheafChartTests F q' hq').obj T ⟶
      ((relativeSpecSymmetricAlgebraAddGrp V).obj (op W')).X) :
    (chartChangePoint F j hq hq' h hj g T x).left = x.left ≫ specMap h W W' g := by
  show (eqToHom (chartTests_obj_overMap F j hq hq' h hj T) ≫
    ((Over.map h).map x ≫ specOver h W W' g)).left = x.left ≫ specMap h W W' g
  have hr : ((Over.map h).map x ≫ specOver h W W' g).left =
      x.left ≫ specMap h W W' g := rfl
  rw [Over.comp_left, chartTests_obj_overMap_eqToHom_left F j hq hq' h hj]
  exact (Category.id_comp _).trans hr

/-- Transporting a point along a commuting square of quasi-coherent sheaves
intertwines the two maps of spectra. -/
theorem chartChangePoint_δ (hj : (AsSmall.down.map j).base.left ≫ eqToHom hq = eqToHom hq' ≫ h)
    (comm : (Scheme.Modules.pullback h).map d.hom ≫ k = f ≫ d'.hom) (T : Over q')
    (x : (normalSheafChartTests F q' hq').obj T ⟶
      ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X) :
    chartChangePoint F j hq hq' h hj k T x ≫
        ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom =
      chartChangePoint F j hq hq' h hj f T
        (x ≫ ((relativeSpecSymmetricAlgebraAddGrp V).map d'.op).hom.hom) := by
  have key : specOver h H H' k ≫ ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom =
      (Over.map h).map (((relativeSpecSymmetricAlgebraAddGrp V).map d'.op).hom.hom) ≫
        specOver h E E' f := by
    symm
    letI := conormalTranslationGrpObjAdapter H'
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationGrpObjAdapter E'
    letI := conormalTranslationGrpObjAdapter E
    letI := conormalTranslationAction d'
    letI := conormalTranslationAction d
    have h1 : (Over.map h).map (1 : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X) ≫ specOver h E E' f = 1 := by
      have hm := conormalChange_point_mul h E E' f
        (v := (1 : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X ⟶
          ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X)) (w := 1)
      rw [mul_one] at hm
      exact mul_eq_left.mp hm.symm
    calc (Over.map h).map (((relativeSpecSymmetricAlgebraAddGrp V).map d'.op).hom.hom) ≫
          specOver h E E' f
        = (Over.map h).map ((𝟙 ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X) •
            (1 : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X ⟶
              ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X)) ≫
            specOver h E E' f := by
          rw [conormalChange_translation, Category.id_comp, mul_one]
      _ = ((Over.map h).map (𝟙 ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X) ≫
            specOver h H H' k) •
            ((Over.map h).map (1 : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X ⟶
              ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X) ≫
              specOver h E E' f) :=
          conormalChange_point_smul h E E' f d d' k comm _ _
      _ = specOver h H H' k ≫ ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom := by
          rw [h1, conormalChange_translation, (Over.map h).map_id, Category.id_comp, mul_one]
  show (eqToHom (chartTests_obj_overMap F j hq hq' h hj T) ≫
      ((Over.map h).map x ≫ specOver h H H' k)) ≫
        ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom =
    eqToHom (chartTests_obj_overMap F j hq hq' h hj T) ≫
      ((Over.map h).map (x ≫ ((relativeSpecSymmetricAlgebraAddGrp V).map d'.op).hom.hom) ≫
        specOver h E E' f)
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [key]

end HodgeAtoms.Stack.CotangentLocal
