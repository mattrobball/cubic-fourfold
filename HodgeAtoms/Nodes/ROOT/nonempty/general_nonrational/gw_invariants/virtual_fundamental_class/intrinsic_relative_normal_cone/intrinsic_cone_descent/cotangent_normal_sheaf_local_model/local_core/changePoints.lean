module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_cone_smooth_map
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal
set_option quotPrecheck false in
local notation "specOver" h:arg E:arg E':arg f:arg =>
  (show (Over.map h).obj ((relativeSpecSymmetricAlgebraAddGrp _).obj (op E')).X ⟶
      ((relativeSpecSymmetricAlgebraAddGrp _).obj (op E)).X from
    (Over.map h).map (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom) ≫
    relativeSpecSymmetricAlgebraPullbackFst h E)

variable {U V : Scheme.{0}} (h : V ⟶ U)
    (E : QuasicoherentSheaf U) (E' : QuasicoherentSheaf V)
    (f : (Scheme.Modules.pullback h).obj E.obj ⟶ E'.obj)

set_option backward.isDefEq.respectTransparency false in
theorem conormalChange_point_apply (T : Over V)
    (t : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv E ((Over.map h).obj T)
      ((Over.map h).map t ≫ specOver h E E' f) =
        (Scheme.Modules.pullbackComp T.hom h).inv.app E.obj ≫
          (Scheme.Modules.pullback T.hom).map f ≫ relativeSpecSymmetricAlgebraPullbackHomEquiv E' T t := by
  obtain ⟨s,hs,he⟩ := relativeSpecSymmetricAlgebraPoint_transition h E E' f T t
  have e : (Over.map h).map t ≫ specOver h E E' f = s := Over.OverMorphism.ext hs.symm
  rw [e]
  exact he

set_option backward.isDefEq.respectTransparency false in
open scoped AddMonObj in
theorem conormalChange_point_mul {T : Over V}
    (v w : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X) :
    letI := conormalTranslationGrpObjAdapter E'
    letI := conormalTranslationGrpObjAdapter E
    (Over.map h).map (v * w) ≫ specOver h E E' f =
      ((Over.map h).map v ≫ specOver h E E' f) * ((Over.map h).map w ≫ specOver h E E' f) := by
  let _ := ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).addGrp
  let _ := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).addGrp
  change (Over.map h).map (v + w) ≫ specOver h E E' f =
      ((Over.map h).map v ≫ specOver h E E' f) + ((Over.map h).map w ≫ specOver h E E' f)
  apply (relativeSpecSymmetricAlgebraPullbackHomAddEquiv E ((Over.map h).obj T)).injective
  rw [map_add]
  simp only [relativeSpecSymmetricAlgebraPullbackHomAddEquiv_apply,
    conormalChange_point_apply h E E' f]
  rw [← relativeSpecSymmetricAlgebraPullbackHomAddEquiv_apply, map_add,
    relativeSpecSymmetricAlgebraPullbackHomAddEquiv_apply,
    relativeSpecSymmetricAlgebraPullbackHomAddEquiv_apply,
    Preadditive.comp_add, Preadditive.comp_add]

set_option backward.isDefEq.respectTransparency false in
theorem conormalChange_translation {H : QuasicoherentSheaf U} (d : E ⟶ H)
    {T : Over U} (v : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X)
    (t : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X) :
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationGrpObjAdapter E
    letI := conormalTranslationAction d
    v • t = (v ≫ ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom) * t := by
  let δ := ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom
  let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X
  let _ := conormalTranslationGrpObjAdapter E
  change CartesianMonoidalCategory.lift v t ≫ (δ ▷ C) ≫ MonObj.mul =
    CartesianMonoidalCategory.lift (v ≫ δ) t ≫ MonObj.mul
  rw [CartesianMonoidalCategory.lift_whiskerRight_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem conormalChange_point_smul {H : QuasicoherentSheaf U} {H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H')
    (k : (Scheme.Modules.pullback h).obj H.obj ⟶ H'.obj)
    (e : (Scheme.Modules.pullback h).map d.hom ≫ k = f ≫ d'.hom)
    {T : Over V} (v : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X)
    (t : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X) :
    letI := conormalTranslationGrpObjAdapter H'
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d'
    letI := conormalTranslationAction d
    (Over.map h).map (v • t) ≫ specOver h E E' f =
      ((Over.map h).map v ≫ specOver h H H' k) • ((Over.map h).map t ≫ specOver h E E' f) := by
  let _ := conormalTranslationGrpObjAdapter E'
  let _ := conormalTranslationGrpObjAdapter E
  let δ := ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom
  let δ' := ((relativeSpecSymmetricAlgebraAddGrp V).map d'.op).hom.hom
  have eq : (Over.map h).map (v ≫ δ') ≫ specOver h E E' f =
      ((Over.map h).map v ≫ specOver h H H' k) ≫ δ := by
    apply (relativeSpecSymmetricAlgebraPullbackHomEquiv E ((Over.map h).obj T)).injective
    dsimp only [δ, δ']
    rw [conormalChange_point_apply h E E' f,
      relativeSpecSymmetricAlgebraAddGrp_map_hom_hom d'.op,
      relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map,
      relativeSpecSymmetricAlgebraAddGrp_map_hom_hom d.op,
      relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map,
      conormalChange_point_apply h H H' k]
    dsimp only [Quiver.Hom.unop_op, unop_op]
    rw [← Category.assoc ((Scheme.Modules.pullback T.hom).map f), ← Functor.map_comp, ← e,
      Functor.map_comp, Category.assoc ((Scheme.Modules.pullback T.hom).map _)]
    exact ((Scheme.Modules.pullbackComp T.hom h).inv.naturality_assoc d.hom _).symm
  rw [conormalChange_translation E' d', conormalChange_translation E d,
    conormalChange_point_mul h E E' f, eq]

end HodgeAtoms.Stack.CotangentLocal
