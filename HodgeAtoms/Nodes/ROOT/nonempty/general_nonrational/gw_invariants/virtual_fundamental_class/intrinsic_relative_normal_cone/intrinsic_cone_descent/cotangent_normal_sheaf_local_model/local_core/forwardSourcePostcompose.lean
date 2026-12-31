module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_zero
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cg_hom_comp_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_triangles_model

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack
namespace CotangentLocal

universe u

variable {Base : Scheme.{u}} {Y W : StackInGroupoids.{u}}
  {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {pY : Y.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
  (B : HodgeAtoms.Cones.PointedContractingA1Action Y W ρ pY)
  {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{1}}
  {Pm Pn : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  (Lm : StructureSheafLinearPicardStack J O Pm)
  (Ln : StructureSheafLinearPicardStack J O Pn)
  (H : PicardStackMorphism Pm Pn
    (fun c => Lm.monoidal c.as.unop) (fun c => Ln.monoidal c.as.unop)
    (fun c => Lm.symmetric c.as.unop) (fun c => Ln.symmetric c.as.unop)
    (fun f => Lm.restrictionMonoidal f) (fun f => Ln.restrictionMonoidal f))
  (hH : PicardStackScalarCompatibility Lm Ln H)
  (V : W.toSchPseudofunctor.CoGrothendieck ⥤ Pm.CoGrothendieck)
  (r : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V.obj w).base))
  (d : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
    let y := V.obj w
    V.obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
      ⟨y.base, (Lm.scalar y.base (r w t)).obj y.fiber⟩)
  (d0 : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
    let y := V.obj w
    letI := Lm.monoidal y.base
    V.obj ⟨w.base, (B.zeroSection.app ⟨op w.base⟩).toFunctor.obj
        ((ρ.app ⟨op w.base⟩).toFunctor.obj w.fiber)⟩ ≅ ⟨y.base, 𝟙_ (Pm.obj ⟨op y.base⟩)⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The scalar comparison postcomposed with a scalar-compatible Picard morphism. -/
noncomputable def normalScalarPostcomposeCmp
    (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)) :
    (V ⋙ Pseudofunctor.CoGrothendieck.map H.toStrongTrans).obj
        ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
      ⟨(V.obj w).base, (Ln.scalar (V.obj w).base (r w t)).obj
        ((V ⋙ Pseudofunctor.CoGrothendieck.map H.toStrongTrans).obj w).fiber⟩ :=
  (Pseudofunctor.CoGrothendieck.map H.toStrongTrans).mapIso (d w t) ≪≫
    (Pseudofunctor.CoGrothendieck.ι Pn (V.obj w).base).mapIso
      ((hH.scalarIso (V.obj w).base (r w t)).app (V.obj w).fiber)

set_option backward.isDefEq.respectTransparency false in
/-- The zero comparison postcomposed with a scalar-compatible Picard morphism. -/
noncomputable def normalScalarPostcomposeZeroCmp
    (w : W.toSchPseudofunctor.CoGrothendieck) :
    letI := Ln.monoidal (V.obj w).base
    (V ⋙ Pseudofunctor.CoGrothendieck.map H.toStrongTrans).obj
        ⟨w.base, (B.zeroSection.app ⟨op w.base⟩).toFunctor.obj
            ((ρ.app ⟨op w.base⟩).toFunctor.obj w.fiber)⟩ ≅
      ⟨(V.obj w).base, 𝟙_ (Pn.obj ⟨op (V.obj w).base⟩)⟩ :=
  (Pseudofunctor.CoGrothendieck.map H.toStrongTrans).mapIso (d0 w) ≪≫
    (Pseudofunctor.CoGrothendieck.ι Pn (V.obj w).base).mapIso
      (asIso (letI := Lm.monoidal (V.obj w).base
        letI := Ln.monoidal (V.obj w).base
        letI := H.braided ⟨op (V.obj w).base⟩
        Functor.OplaxMonoidal.η ((H.toStrongTrans.app ⟨op (V.obj w).base⟩).toFunctor)))

set_option backward.isDefEq.respectTransparency false in
/-- A scaled arrow intertwines with a scalar-compatible Picard morphism. -/
theorem scaledFrom_mapH {x y : Pm.CoGrothendieck} (e : x ⟶ y)
    (s : O.obj.obj (op y.base)) (r0 : O.obj.obj (op x.base))
    (h : r0 = O.obj.map e.base.op s) :
    (Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map
        (normalPicardScaledArrowFrom Lm e s r0 h) ≫
      (Pseudofunctor.CoGrothendieck.ι Pn y.base).map
        ((hH.scalarIso y.base s).hom.app y.fiber) =
    (Pseudofunctor.CoGrothendieck.ι Pn x.base).map
        ((hH.scalarIso x.base r0).hom.app x.fiber) ≫
      normalPicardScaledArrowFrom Ln
        ((Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map e) s r0 h := by
  subst h
  rw [normalPicardScaledArrowFrom_eq, normalPicardScaledArrowFrom_eq]
  have hmapmk : ∀ {a b : Pm.CoGrothendieck} (f : a ⟶ b),
      (Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map f =
        Pseudofunctor.CoGrothendieck.Hom.mk
          (X := (Pseudofunctor.CoGrothendieck.map H.toStrongTrans).obj a)
          (Y := (Pseudofunctor.CoGrothendieck.map H.toStrongTrans).obj b) f.base
          (((H.toStrongTrans.app ⟨op a.base⟩).toFunctor.map f.fiber) ≫
            (H.toStrongTrans.naturality f.base.op.toLoc).hom.toNatTrans.app b.fiber) := by
    intro a b f
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp) ?_
    simp [CategoryTheory.Pseudofunctor.CoGrothendieck.map_map_fiber]
  rw [hmapmk, cgHom_comp_ι_map, ι_map_comp_cgHom]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  have hrest := hH.restriction e.base s y.fiber
  have hnat := (hH.scalarIso x.base (O.obj.map e.base.op s)).hom.naturality e.fiber
  simp only [Functor.comp_obj, Functor.comp_map] at hnat
  simp only [CategoryTheory.Pseudofunctor.CoGrothendieck.map_map_fiber,
    CategoryTheory.Functor.map_comp, eqToHom_refl, Category.id_comp, Category.comp_id,
    Category.assoc]
  have h1 := congrArg (· ≫ (Ln.scalarRestriction e.base s).inv.app
    ((H.toStrongTrans.app ⟨op y.base⟩).toFunctor.obj y.fiber)) hrest
  simp only [Category.assoc, Functor.comp_obj, Iso.hom_inv_id_app, Category.comp_id] at h1
  have h2 : (H.toStrongTrans.app ⟨op x.base⟩).toFunctor.map
        ((Lm.scalarRestriction e.base s).inv.app y.fiber) ≫
      ((H.toStrongTrans.naturality e.base.op.toLoc).hom.toNatTrans.app
          ((Lm.scalar y.base s).obj y.fiber) ≫
        (Pn.map e.base.op.toLoc).toFunctor.map ((hH.scalarIso y.base s).hom.app y.fiber)) =
      (hH.scalarIso x.base (O.obj.map e.base.op s)).hom.app
          ((Pm.map e.base.op.toLoc).toFunctor.obj y.fiber) ≫
        (Ln.scalar x.base (O.obj.map e.base.op s)).map
          ((H.toStrongTrans.naturality e.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
          (Ln.scalarRestriction e.base s).inv.app
            ((H.toStrongTrans.app ⟨op y.base⟩).toFunctor.obj y.fiber) := by
    rw [← h1]
    simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
  calc (H.toStrongTrans.app ⟨op x.base⟩).toFunctor.map
          ((Lm.scalar x.base (O.obj.map e.base.op s)).map e.fiber) ≫
        (H.toStrongTrans.app ⟨op x.base⟩).toFunctor.map
          ((Lm.scalarRestriction e.base s).inv.app y.fiber) ≫
          (H.toStrongTrans.naturality e.base.op.toLoc).hom.toNatTrans.app
            ((Lm.scalar y.base s).obj y.fiber) ≫
            (Pn.map e.base.op.toLoc).toFunctor.map ((hH.scalarIso y.base s).hom.app y.fiber)
      = (H.toStrongTrans.app ⟨op x.base⟩).toFunctor.map
            ((Lm.scalar x.base (O.obj.map e.base.op s)).map e.fiber) ≫
          ((hH.scalarIso x.base (O.obj.map e.base.op s)).hom.app
              ((Pm.map e.base.op.toLoc).toFunctor.obj y.fiber) ≫
            (Ln.scalar x.base (O.obj.map e.base.op s)).map
              ((H.toStrongTrans.naturality e.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
              (Ln.scalarRestriction e.base s).inv.app
                ((H.toStrongTrans.app ⟨op y.base⟩).toFunctor.obj y.fiber)) := by
        simp only
        rw [h2]
    _ = (hH.scalarIso x.base (O.obj.map e.base.op s)).hom.app x.fiber ≫
          (Ln.scalar x.base (O.obj.map e.base.op s)).map
            ((H.toStrongTrans.app ⟨op x.base⟩).toFunctor.map e.fiber) ≫
            (Ln.scalar x.base (O.obj.map e.base.op s)).map
              ((H.toStrongTrans.naturality e.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
              (Ln.scalarRestriction e.base s).inv.app
                ((H.toStrongTrans.app ⟨op y.base⟩).toFunctor.obj y.fiber) := by
        simp only [← Category.assoc]
        rw [hnat]
    _ = (hH.scalarIso x.base (O.obj.map e.base.op s)).hom.app x.fiber ≫
          (Ln.scalar x.base (O.obj.map e.base.op s)).map
            ((H.toStrongTrans.app ⟨op x.base⟩).toFunctor.map e.fiber ≫
              (H.toStrongTrans.naturality e.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
            (Ln.scalarRestriction e.base s).inv.app
              ((H.toStrongTrans.app ⟨op y.base⟩).toFunctor.obj y.fiber) := by
        have hcomp := (CategoryTheory.Functor.map_comp
          (Ln.scalar x.base (O.obj.map e.base.op s))
          ((H.toStrongTrans.app ⟨op x.base⟩).toFunctor.map e.fiber)
          ((H.toStrongTrans.naturality e.base.op.toLoc).hom.toNatTrans.app y.fiber)).symm
        simp only
        rw [← Category.assoc _ _ ((Ln.scalarRestriction e.base s).inv.app
          ((H.toStrongTrans.app ⟨op y.base⟩).toFunctor.obj y.fiber)), hcomp]
    _ = (hH.scalarIso x.base (O.obj.map e.base.op s)).hom.app x.fiber ≫
          (Ln.scalar ((Pseudofunctor.CoGrothendieck.map H.toStrongTrans).obj x).base
            (O.obj.map e.base.op s)).map
            ((H.toStrongTrans.app ⟨op x.base⟩).toFunctor.map e.fiber) ≫
            (Ln.scalar ((Pseudofunctor.CoGrothendieck.map H.toStrongTrans).obj x).base
              (O.obj.map e.base.op s)).map
              ((H.toStrongTrans.naturality e.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
              (Ln.scalarRestriction
                ((Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map e).base s).inv.app
                ((Pseudofunctor.CoGrothendieck.map H.toStrongTrans).obj y).fiber := by
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transporting a change of scalar intertwines with the scalar comparison. -/
theorem scalarIso_eqToHom_comm {c : C} (p : Pm.obj ⟨op c⟩) {a b : O.obj.obj (op c)}
    (h : a = b) :
    (Pseudofunctor.CoGrothendieck.ι Pn c).map ((hH.scalarIso c a).hom.app p) ≫
        eqToHom (congrArg (fun s => (⟨c, (Ln.scalar c s).obj
          ((H.toStrongTrans.app ⟨op c⟩).toFunctor.obj p)⟩ : Pn.CoGrothendieck)) h) =
      (Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map
          (eqToHom (congrArg (fun s => (⟨c, (Lm.scalar c s).obj p⟩ :
            Pm.CoGrothendieck)) h)) ≫
        (Pseudofunctor.CoGrothendieck.ι Pn c).map ((hH.scalarIso c b).hom.app p) := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition preserves the zero and restriction coherence. -/
theorem normalScalarPostcompose_coherence
    (hcoh : normalGlobalScalarCoherence B Lm V r d d0) :
    normalGlobalScalarCoherence B Ln
      (V ⋙ Pseudofunctor.CoGrothendieck.map H.toStrongTrans) r
      (normalScalarPostcomposeCmp B Lm Ln H hH V r d)
      (normalScalarPostcomposeZeroCmp B Lm Ln H V d0) := by
  rw [normalGlobalScalarCoherence_iff]
  have hcoh' := (normalGlobalScalarCoherence_iff B Lm V r d d0).mp hcoh
  refine And.intro (fun z => ?_) (fun {z w} f s => ?_)
  · obtain ⟨h0, heq⟩ := hcoh'.1 z
    refine ⟨h0, ?_⟩
    have hz := hH.zero (V.obj z).base (V.obj z).fiber
    let := Lm.monoidal (V.obj z).base
    let := Ln.monoidal (V.obj z).base
    let := H.braided ⟨op (V.obj z).base⟩
    simp only [normalScalarPostcomposeCmp, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
      Functor.comp_obj, Functor.comp_map]
    erw [← Category.assoc _ _ ((Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
      ((Ln.scalarZero (V.obj z).base).hom.app
        ((H.toStrongTrans.app ⟨op (V.obj z).base⟩).toFunctor.obj (V.obj z).fiber))),
      scalarIso_eqToHom_comm Lm Ln H hH (V.obj z).fiber h0]
    simp only [← CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hz, CategoryTheory.Functor.map_comp, ← coGrothendieckMap_map_ι]
    simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
    rw [heq]
    simp only [normalScalarPostcomposeZeroCmp, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  · obtain ⟨hRes, heq⟩ := hcoh'.2 f s
    refine ⟨hRes, ?_⟩
    simp only [normalScalarPostcomposeCmp, Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map,
      Category.assoc]
    erw [← scaledFrom_mapH Lm Ln H hH (V.map f) (r w s) (r z (f.base.appTop s)) hRes]
    simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    rw [heq]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition preserves the unit and multiplication coherence. -/
theorem normalScalarPostcompose_unitMul
    (hum : normalGlobalScalarUnitMulCoherence B Lm V r d) :
    normalGlobalScalarUnitMulCoherence B Ln
      (V ⋙ Pseudofunctor.CoGrothendieck.map H.toStrongTrans) r
      (normalScalarPostcomposeCmp B Lm Ln H hH V r d) := by
  rw [normalGlobalScalarUnitMulCoherence_iff]
  have hum' := (normalGlobalScalarUnitMulCoherence_iff B Lm V r d).mp hum
  refine And.intro (fun z => ?_) (fun z s t => ?_)
  · obtain ⟨h1, heq⟩ := hum'.1 z
    refine ⟨h1, ?_⟩
    have hone := hH.one (V.obj z).base (V.obj z).fiber
    simp only [normalScalarPostcomposeCmp, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
      Functor.comp_obj, Functor.comp_map]
    erw [← Category.assoc _ _ ((Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
      ((Ln.scalarOne (V.obj z).base).hom.app
        ((H.toStrongTrans.app ⟨op (V.obj z).base⟩).toFunctor.obj (V.obj z).fiber))),
      scalarIso_eqToHom_comm Lm Ln H hH (V.obj z).fiber h1]
    simp only [← CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hone, ← coGrothendieckMap_map_ι]
    simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
    rw [heq]
    exact CategoryTheory.Functor.map_id _ _
  · obtain ⟨hm, hRes, heq⟩ := hum'.2 z s t
    have hbase : ((normalScalarPostcomposeCmp B Lm Ln H hH V r d z t).hom).base =
        ((d z t).hom).base := by
      show ((d z t).hom).base ≫ 𝟙 (V.obj z).base = ((d z t).hom).base
      exact CategoryTheory.Category.comp_id _
    have hRes' : r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s =
        O.obj.map ((normalScalarPostcomposeCmp B Lm Ln H hH V r d z t).hom.base).op (r z s) := by
      rw [hbase]
      exact hRes
    refine ⟨hm, hRes', ?_⟩
    have hmul := hH.mul (V.obj z).base (r z s) (r z t) (V.obj z).fiber
    have hg : r z s = O.obj.map ((Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
        ((hH.scalarIso (V.obj z).base (r z t)).hom.app (V.obj z).fiber)).base.op (r z s) :=
      (O.obj.map_id_apply (op (V.obj z).base) (r z s)).symm
    have key : (Pseudofunctor.CoGrothendieck.ι Pn
            (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).base).map
          ((hH.scalarIso (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).base
            (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s)).hom.app
            (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).fiber) ≫
        normalPicardScaledArrowFrom Ln
          (normalScalarPostcomposeCmp B Lm Ln H hH V r d z t).hom (r z s)
          (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s) hRes' =
      (Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map
          (normalPicardScaledArrowFrom Lm (d z t).hom (r z s)
            (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s) hRes) ≫
        (Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
          (((hH.scalarIso (V.obj z).base (r z s)).hom.app
              ((Lm.scalar (V.obj z).base (r z t)).obj (V.obj z).fiber)) ≫
            (Ln.scalar (V.obj z).base (r z s)).map
              ((hH.scalarIso (V.obj z).base (r z t)).hom.app (V.obj z).fiber)) := by
      calc (Pseudofunctor.CoGrothendieck.ι Pn
              (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).base).map
            ((hH.scalarIso (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).base
              (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s)).hom.app
              (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).fiber) ≫
          normalPicardScaledArrowFrom Ln
            (normalScalarPostcomposeCmp B Lm Ln H hH V r d z t).hom (r z s)
            (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s) hRes'
        = (Pseudofunctor.CoGrothendieck.ι Pn
              (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).base).map
            ((hH.scalarIso (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).base
              (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s)).hom.app
              (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).fiber) ≫
          normalPicardScaledArrowFrom Ln
            ((Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map ((d z t).hom) ≫
              (Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
                ((hH.scalarIso (V.obj z).base (r z t)).hom.app (V.obj z).fiber)) (r z s)
            (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s) hRes' := rfl
      _ = (Pseudofunctor.CoGrothendieck.ι Pn
              (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).base).map
            ((hH.scalarIso (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).base
              (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s)).hom.app
              (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).fiber) ≫
          (normalPicardScaledArrowFrom Ln
              ((Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map ((d z t).hom)) (r z s)
              (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s) hRes ≫
            normalPicardScaledArrowFrom Ln
              ((Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
                ((hH.scalarIso (V.obj z).base (r z t)).hom.app (V.obj z).fiber)) (r z s) (r z s) hg) :=
          congrArg _ (normalPicardScaledArrowFrom_comp Ln
            ((Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map ((d z t).hom))
            ((Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
              ((hH.scalarIso (V.obj z).base (r z t)).hom.app (V.obj z).fiber)) (r z s) (r z s)
            (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s) hg hRes hRes')
      _ = (Pseudofunctor.CoGrothendieck.ι Pn
              (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).base).map
            ((hH.scalarIso (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).base
              (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s)).hom.app
              (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).fiber) ≫
          (normalPicardScaledArrowFrom Ln
              ((Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map ((d z t).hom)) (r z s)
              (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s) hRes ≫
            (Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
              ((Ln.scalar (V.obj z).base (r z s)).map
                ((hH.scalarIso (V.obj z).base (r z t)).hom.app (V.obj z).fiber))) :=
          congrArg₂ (· ≫ ·) rfl (congrArg (_ ≫ ·)
            (normalPicardScaledArrowFrom_ι_map Ln
              ((hH.scalarIso (V.obj z).base (r z t)).hom.app (V.obj z).fiber) (r z s) hg))
      _ = ((Pseudofunctor.CoGrothendieck.ι Pn
              (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).base).map
            ((hH.scalarIso (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).base
              (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s)).hom.app
              (V.obj ⟨z.base, (B.m z.base t).obj z.fiber⟩).fiber) ≫
          normalPicardScaledArrowFrom Ln
            ((Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map ((d z t).hom)) (r z s)
            (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s) hRes) ≫
          (Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
            ((Ln.scalar (V.obj z).base (r z s)).map
              ((hH.scalarIso (V.obj z).base (r z t)).hom.app (V.obj z).fiber)) :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map
            (normalPicardScaledArrowFrom Lm (d z t).hom (r z s)
              (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s) hRes) ≫
          (Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
            ((hH.scalarIso (V.obj z).base (r z s)).hom.app
              ((Lm.scalar (V.obj z).base (r z t)).obj (V.obj z).fiber))) ≫
          (Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
            ((Ln.scalar (V.obj z).base (r z s)).map
              ((hH.scalarIso (V.obj z).base (r z t)).hom.app (V.obj z).fiber)) :=
          congrArg (· ≫ _) (scaledFrom_mapH Lm Ln H hH ((d z t).hom) (r z s)
            (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s) hRes).symm
      _ = (Pseudofunctor.CoGrothendieck.map H.toStrongTrans).map
            (normalPicardScaledArrowFrom Lm (d z t).hom (r z s)
              (r ⟨z.base, (B.m z.base t).obj z.fiber⟩ s) hRes) ≫
          (Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
            (((hH.scalarIso (V.obj z).base (r z s)).hom.app
                ((Lm.scalar (V.obj z).base (r z t)).obj (V.obj z).fiber)) ≫
              (Ln.scalar (V.obj z).base (r z s)).map
                ((hH.scalarIso (V.obj z).base (r z t)).hom.app (V.obj z).fiber)) :=
          (CategoryTheory.Category.assoc _ _ _).trans (congrArg _
            (CategoryTheory.Functor.map_comp _ _ _).symm)
    simp only [normalScalarPostcomposeCmp, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
      Functor.comp_obj, Functor.comp_map]
    erw [← Category.assoc _ _ ((Pseudofunctor.CoGrothendieck.ι Pn (V.obj z).base).map
      ((Ln.scalarMul (V.obj z).base (r z s) (r z t)).hom.app
        ((H.toStrongTrans.app ⟨op (V.obj z).base⟩).toFunctor.obj (V.obj z).fiber))),
      scalarIso_eqToHom_comm Lm Ln H hH (V.obj z).fiber hm]
    simp only [← CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hmul]
    simp only [CategoryTheory.Functor.map_comp, ← coGrothendieckMap_map_ι]
    simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
    rw [heq]
    simp only [CategoryTheory.Functor.map_comp]
    erw [key]
    simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp]

end CotangentLocal
end HodgeAtoms.Stack
