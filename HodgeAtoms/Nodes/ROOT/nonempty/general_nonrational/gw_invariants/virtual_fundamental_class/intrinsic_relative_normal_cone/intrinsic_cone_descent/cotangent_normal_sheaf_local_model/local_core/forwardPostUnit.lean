module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cg_hom_comp_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.heq

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

variable {Base : Scheme.{0}} {X Y W : StackInGroupoids.{0}}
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

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardPostUnit (Rm : C ⥤ Pm.CoGrothendieck) (Rn : C ⥤ Pn.CoGrothendieck)
    (hm : IsPicardUnitSection Lm Rm) (hn : IsPicardUnitSection Ln Rn) :
    ∃ η : Rm ⋙ map H.toStrongTrans ≅ Rn, ∀ x : C,
      letI := Lm.monoidal x
      letI := Ln.monoidal x
      letI := H.braided ⟨op x⟩
      HEq (η.hom.app x) ((Pseudofunctor.CoGrothendieck.ι Pn x).map
        (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op x⟩).toFunctor)) := by
  refine ⟨NatIso.ofComponents (fun x =>
      (map H.toStrongTrans).mapIso (eqToIso (hm.obj x)) ≪≫
        (Pseudofunctor.CoGrothendieck.ι Pn x).mapIso
          (asIso (letI := Lm.monoidal x
            letI := Ln.monoidal x
            letI := H.braided ⟨op x⟩
            Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op x⟩).toFunctor)) ≪≫
        (eqToIso (hn.obj x)).symm) ?_, ?_⟩
  · intro x y f
    letI := Lm.monoidal x
    letI := Lm.monoidal y
    letI := Ln.monoidal x
    letI := Ln.monoidal y
    letI := Lm.restrictionMonoidal f.op.toLoc
    letI := Ln.restrictionMonoidal f.op.toLoc
    letI := H.braided ⟨op x⟩
    letI := H.braided ⟨op y⟩
    letI := H.naturalityMonoidal f.op.toLoc
    have hmtrans : Rm.map f ≫ eqToHom (hm.obj y) =
        eqToHom (hm.obj x) ≫ Pseudofunctor.CoGrothendieck.Hom.mk (F := Pm)
          (X := ⟨x, 𝟙_ (Pm.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pm.obj ⟨op y⟩)⟩) f
          (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor) := by
      apply eq_of_heq
      have step1 : HEq (Rm.map f ≫ eqToHom (hm.obj y)) (Rm.map f) :=
        CategoryTheory.comp_eqToHom_heq _ _
      have step2 : HEq (Rm.map f)
          (Pseudofunctor.CoGrothendieck.Hom.mk (F := Pm)
            (X := ⟨x, 𝟙_ (Pm.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pm.obj ⟨op y⟩)⟩) f
            (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor)) := hm.map f
      have step3 : HEq (eqToHom (hm.obj x) ≫
            Pseudofunctor.CoGrothendieck.Hom.mk (F := Pm)
              (X := ⟨x, 𝟙_ (Pm.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pm.obj ⟨op y⟩)⟩) f
              (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor))
          (Pseudofunctor.CoGrothendieck.Hom.mk (F := Pm)
            (X := ⟨x, 𝟙_ (Pm.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pm.obj ⟨op y⟩)⟩) f
            (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor)) :=
        heq_eqToHom_comp _ _
      exact (step1.trans step2).trans step3.symm
    have hntrans : eqToHom (hn.obj x).symm ≫ Rn.map f =
        Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
          (X := ⟨x, 𝟙_ (Pn.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pn.obj ⟨op y⟩)⟩) f
          (Functor.LaxMonoidal.ε (Pn.map f.op.toLoc).toFunctor) ≫
          eqToHom (hn.obj y).symm := by
      apply eq_of_heq
      have step1 : HEq (eqToHom (hn.obj x).symm ≫ Rn.map f) (Rn.map f) :=
        heq_eqToHom_comp _ _
      have step2 : HEq (Rn.map f)
          (Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
            (X := ⟨x, 𝟙_ (Pn.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pn.obj ⟨op y⟩)⟩) f
            (Functor.LaxMonoidal.ε (Pn.map f.op.toLoc).toFunctor)) := hn.map f
      have step3 : HEq (Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
            (X := ⟨x, 𝟙_ (Pn.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pn.obj ⟨op y⟩)⟩) f
            (Functor.LaxMonoidal.ε (Pn.map f.op.toLoc).toFunctor) ≫
            eqToHom (hn.obj y).symm)
          (Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
            (X := ⟨x, 𝟙_ (Pn.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pn.obj ⟨op y⟩)⟩) f
            (Functor.LaxMonoidal.ε (Pn.map f.op.toLoc).toFunctor)) :=
        CategoryTheory.comp_eqToHom_heq _ _
      exact (step1.trans step2).trans step3.symm
    have keyfiber : (H.toStrongTrans.app ⟨op x⟩).toFunctor.map
          (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor) ≫
        ((H.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
            (𝟙_ (Pm.obj ⟨op y⟩)) ≫
          (Pn.map f.op.toLoc).toFunctor.map
            (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op y⟩).toFunctor)) =
      Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op x⟩).toFunctor ≫
        Functor.LaxMonoidal.ε (Pn.map f.op.toLoc).toFunctor := by
      have hunit := @NatTrans.IsMonoidal.unit _ _ (Lm.monoidal y) _ _ (Ln.monoidal x)
        _ _ _ _ _ (H.naturalityMonoidal f.op.toLoc)
      simp only [Functor.LaxMonoidal.comp_ε] at hunit
      have h2 := congrArg
        (fun φ => Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op x⟩).toFunctor ≫ φ) hunit
      simp only [← Category.assoc, Functor.Monoidal.η_ε, Category.id_comp] at h2
      rw [← Category.assoc, h2]
      simp only [Category.assoc, ← Functor.map_comp, Functor.Monoidal.ε_η]
      cat_disch
    have hmapcart : (map H.toStrongTrans).map
          (Pseudofunctor.CoGrothendieck.cartesianLift (𝟙_ (Pm.obj ⟨op y⟩)) f) =
        Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
          (X := ⟨x, (H.toStrongTrans.app ⟨op x⟩).toFunctor.obj
            ((Pm.map f.op.toLoc).toFunctor.obj (𝟙_ (Pm.obj ⟨op y⟩)))⟩)
          (Y := ⟨y, (H.toStrongTrans.app ⟨op y⟩).toFunctor.obj
            (𝟙_ (Pm.obj ⟨op y⟩))⟩) f
          ((H.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
            (𝟙_ (Pm.obj ⟨op y⟩))) := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp) ?_
      simp [CategoryTheory.Pseudofunctor.CoGrothendieck.map_map_fiber]
    have hcore : (map H.toStrongTrans).map
          (Pseudofunctor.CoGrothendieck.Hom.mk (F := Pm)
            (X := ⟨x, 𝟙_ (Pm.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pm.obj ⟨op y⟩)⟩) f
            (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor)) ≫
          (Pseudofunctor.CoGrothendieck.ι Pn y).map
            (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op y⟩).toFunctor) =
        (Pseudofunctor.CoGrothendieck.ι Pn x).map
            (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op x⟩).toFunctor) ≫
          Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
            (X := ⟨x, 𝟙_ (Pn.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pn.obj ⟨op y⟩)⟩) f
            (Functor.LaxMonoidal.ε (Pn.map f.op.toLoc).toFunctor) := by
      calc (map H.toStrongTrans).map
            (Pseudofunctor.CoGrothendieck.Hom.mk (F := Pm)
              (X := ⟨x, 𝟙_ (Pm.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pm.obj ⟨op y⟩)⟩) f
              (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor)) ≫
            (Pseudofunctor.CoGrothendieck.ι Pn y).map
              (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op y⟩).toFunctor)
          = (map H.toStrongTrans).map
              ((Pseudofunctor.CoGrothendieck.ι Pm x).map
                  (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor) ≫
                Pseudofunctor.CoGrothendieck.cartesianLift
                  (𝟙_ (Pm.obj ⟨op y⟩)) f) ≫
              (Pseudofunctor.CoGrothendieck.ι Pn y).map
                (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op y⟩).toFunctor) := by
            rw [ι_map_comp_cartesianLift]
        _ = ((Pseudofunctor.CoGrothendieck.ι Pn x).map
                ((H.toStrongTrans.app ⟨op x⟩).toFunctor.map
                  (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor)) ≫
              Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
                (X := ⟨x, (H.toStrongTrans.app ⟨op x⟩).toFunctor.obj
                  ((Pm.map f.op.toLoc).toFunctor.obj (𝟙_ (Pm.obj ⟨op y⟩)))⟩)
                (Y := ⟨y, (H.toStrongTrans.app ⟨op y⟩).toFunctor.obj
                  (𝟙_ (Pm.obj ⟨op y⟩))⟩) f
                ((H.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  (𝟙_ (Pm.obj ⟨op y⟩)))) ≫
              (Pseudofunctor.CoGrothendieck.ι Pn y).map
                (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op y⟩).toFunctor) := by
            rw [Functor.map_comp, coGrothendieck_map_ι_map, hmapcart]
        _ = (Pseudofunctor.CoGrothendieck.ι Pn x).map
              ((H.toStrongTrans.app ⟨op x⟩).toFunctor.map
                (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor)) ≫
              (Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
                (X := ⟨x, (H.toStrongTrans.app ⟨op x⟩).toFunctor.obj
                  ((Pm.map f.op.toLoc).toFunctor.obj (𝟙_ (Pm.obj ⟨op y⟩)))⟩)
                (Y := ⟨y, (H.toStrongTrans.app ⟨op y⟩).toFunctor.obj
                  (𝟙_ (Pm.obj ⟨op y⟩))⟩) f
                ((H.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  (𝟙_ (Pm.obj ⟨op y⟩))) ≫
                (Pseudofunctor.CoGrothendieck.ι Pn y).map
                  (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op y⟩).toFunctor)) :=
          Category.assoc _ _ _
        _ = (Pseudofunctor.CoGrothendieck.ι Pn x).map
              ((H.toStrongTrans.app ⟨op x⟩).toFunctor.map
                (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor)) ≫
              Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
                (X := ⟨x, (H.toStrongTrans.app ⟨op x⟩).toFunctor.obj
                  ((Pm.map f.op.toLoc).toFunctor.obj (𝟙_ (Pm.obj ⟨op y⟩)))⟩)
                (Y := ⟨y, 𝟙_ (Pn.obj ⟨op y⟩)⟩) f
                ((H.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                    (𝟙_ (Pm.obj ⟨op y⟩)) ≫
                  (Pn.map f.op.toLoc).toFunctor.map
                    (Functor.OplaxMonoidal.η
                      (H.toStrongTrans.app ⟨op y⟩).toFunctor)) := by
            rw [cgHom_comp_ι_map]
        _ = Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
              (X := ⟨x, (H.toStrongTrans.app ⟨op x⟩).toFunctor.obj
                (𝟙_ (Pm.obj ⟨op x⟩))⟩)
              (Y := ⟨y, 𝟙_ (Pn.obj ⟨op y⟩)⟩) f
              (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op x⟩).toFunctor ≫
                Functor.LaxMonoidal.ε (Pn.map f.op.toLoc).toFunctor) := by
            rw [ι_map_comp_cgHom]
            exact congrArg
              (Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
                (X := ⟨x, (H.toStrongTrans.app ⟨op x⟩).toFunctor.obj
                  (𝟙_ (Pm.obj ⟨op x⟩))⟩)
                (Y := ⟨y, 𝟙_ (Pn.obj ⟨op y⟩)⟩) f) keyfiber
        _ = (Pseudofunctor.CoGrothendieck.ι Pn x).map
              (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op x⟩).toFunctor) ≫
              Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
                (X := ⟨x, 𝟙_ (Pn.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pn.obj ⟨op y⟩)⟩) f
                (Functor.LaxMonoidal.ε (Pn.map f.op.toLoc).toFunctor) :=
          (ι_map_comp_cgHom f _ _).symm
    simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Iso.symm_hom,
      eqToIso.inv, asIso_hom, Functor.comp_obj, Functor.comp_map, Category.assoc]
    calc (map H.toStrongTrans).map (Rm.map f) ≫
          (map H.toStrongTrans).map (eqToHom (hm.obj y)) ≫
          (Pseudofunctor.CoGrothendieck.ι Pn y).map
            (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op y⟩).toFunctor) ≫
          eqToHom (hn.obj y).symm
        = ((map H.toStrongTrans).map (Rm.map f ≫ eqToHom (hm.obj y)) ≫
            (Pseudofunctor.CoGrothendieck.ι Pn y).map
              (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op y⟩).toFunctor)) ≫
            eqToHom (hn.obj y).symm := by
          rw [← Category.assoc ((map H.toStrongTrans).map (Rm.map f))
            ((map H.toStrongTrans).map (eqToHom (hm.obj y)))
            ((Pseudofunctor.CoGrothendieck.ι Pn y).map
              (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op y⟩).toFunctor) ≫
              eqToHom (hn.obj y).symm), ← Functor.map_comp, Category.assoc]
      _ = ((map H.toStrongTrans).map
            (eqToHom (hm.obj x) ≫
              Pseudofunctor.CoGrothendieck.Hom.mk (F := Pm)
                (X := ⟨x, 𝟙_ (Pm.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pm.obj ⟨op y⟩)⟩) f
                (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor)) ≫
            (Pseudofunctor.CoGrothendieck.ι Pn y).map
              (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op y⟩).toFunctor)) ≫
            eqToHom (hn.obj y).symm := by
          rw [hmtrans]
      _ = (map H.toStrongTrans).map (eqToHom (hm.obj x)) ≫
            ((map H.toStrongTrans).map
              (Pseudofunctor.CoGrothendieck.Hom.mk (F := Pm)
                (X := ⟨x, 𝟙_ (Pm.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pm.obj ⟨op y⟩)⟩) f
                (Functor.LaxMonoidal.ε (Pm.map f.op.toLoc).toFunctor)) ≫
              (Pseudofunctor.CoGrothendieck.ι Pn y).map
                (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op y⟩).toFunctor)) ≫
            eqToHom (hn.obj y).symm := by
          simp only [Functor.map_comp, Category.assoc]
      _ = (map H.toStrongTrans).map (eqToHom (hm.obj x)) ≫
            ((Pseudofunctor.CoGrothendieck.ι Pn x).map
                (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op x⟩).toFunctor) ≫
              Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
                (X := ⟨x, 𝟙_ (Pn.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pn.obj ⟨op y⟩)⟩) f
                (Functor.LaxMonoidal.ε (Pn.map f.op.toLoc).toFunctor)) ≫
            eqToHom (hn.obj y).symm := by
          rw [hcore]
      _ = (map H.toStrongTrans).map (eqToHom (hm.obj x)) ≫
            (Pseudofunctor.CoGrothendieck.ι Pn x).map
              (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op x⟩).toFunctor) ≫
            eqToHom (hn.obj x).symm ≫ Rn.map f := by
          rw [Category.assoc
            ((Pseudofunctor.CoGrothendieck.ι Pn x).map
              (Functor.OplaxMonoidal.η (H.toStrongTrans.app ⟨op x⟩).toFunctor))
            (Pseudofunctor.CoGrothendieck.Hom.mk (F := Pn)
              (X := ⟨x, 𝟙_ (Pn.obj ⟨op x⟩)⟩) (Y := ⟨y, 𝟙_ (Pn.obj ⟨op y⟩)⟩) f
              (Functor.LaxMonoidal.ε (Pn.map f.op.toLoc).toFunctor))
            (eqToHom (hn.obj y).symm), ← hntrans]
  · intro x
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom,
      eqToIso.hom, Iso.symm_hom, eqToIso.inv, asIso_hom]
    rw [eqToHom_map]
    exact heq_eqToHom_conj _ _ _

end HodgeAtoms.Stack.CotangentLocal
