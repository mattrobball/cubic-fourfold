module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_target_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale_total.relative_dm_cotangent_etale_level_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale_total.relative_dm_cotangent_etale_level_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale_total.relative_dm_cotangent_etale_level_coherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_source_augmentation_lift_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_source_map_repr_etale_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- At each semisimplicial degree `n` and for each equality witnessing
commutativity of the induced Čech square, the induced map of algebraic
spaces `U'_n → U_n ×_{V_n} V'_n` is étale, when the presentation map lifts
a representable étale map `g : Y → X` of stacks over the identity on `S`. -/
@[blueprint "relative_dm_cotangent_etale_level_etale"]
theorem relativeDmCotangentEtale_level_etale
    {X Y S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom Y X}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack S)
    (hg : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) g)
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation (g.vcomp f)}
    (P : RelativeDmCotangentPresentationMap A B g (𝟙 S.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := Y.toSchPseudofunctor) (b := S.toSchPseudofunctor)
        (g.vcomp f)).symm)
    (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdY := stackIdentity_isRepresentable Y
    let hIdS := stackIdentity_isRepresentable S
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (𝟙 S.toSchPseudofunctor)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (𝟙 S.toSchPseudofunctor)).symm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY g g cellX A.source B.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS idS idS hIdS hIdS
      (𝟙 S.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cellS
      A.base B.base P.baseMap P.baseComm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS hY.isAlgebraicStack idS idY
      hIdS hIdY (g.vcomp f) (g.vcomp f) cellF' B.base B.source B.chartMap B.chartComm
    ∀ (hw : p.app n ≫ d.app n = d'.app n ≫ q.app n),
      let Z : AlgSpace.{u} :=
        ⟨pullback (d.app n).hom (q.app n).hom,
          isAlgebraicSpace_pullback (d.app n).hom (q.app n).hom
            ((relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.1).property
            ((relativeCechAlgebraicSpaceModels hS idS hIdS B.base n).1.1).property
            ((relativeCechAlgebraicSpaceModels hS idS hIdS A.base n).1.1).property⟩
      let lift :
          (strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idY B.source.map)
            (fun m => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY B.source m).1.1)
            (fun m => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY B.source m).1.2)).obj n ⟶ Z :=
        ObjectProperty.homMk (pullback.lift (p.app n).hom (d'.app n).hom
          (congrArg InducedCategory.Hom.hom hw))
      IsEtaleSpaceHom lift := by
  dsimp only
  intro hw
  let fstP := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
  let sndP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
  let isoP := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
  let ach := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
    g (g.vcomp f) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm
  let j := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
    (𝟙 X.toSchPseudofunctor) f
    ((Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).symm)
  let h1 : j ≫ fstP ≅ 𝟙 X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (𝟙 S.toSchPseudofunctor) _ _ _
  have h2 : fstP ≫ j ≅ 𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} f
      (𝟙 S.toSchPseudofunctor)) := by
    refine TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} f (𝟙 S.toSchPseudofunctor) ?_ ?_ ?_
    · exact (α_ fstP j fstP) ≪≫ Bicategory.whiskerLeftIso _ h1 ≪≫
        Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm
    · exact (α_ fstP j sndP) ≪≫ Bicategory.whiskerLeftIso _
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f
          (𝟙 S.toSchPseudofunctor) _ _ _) ≪≫ isoP ≪≫
        Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm
    · have hj := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} f
        (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) f
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f) ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).symm)
      dsimp only [j, h1, fstP, sndP, isoP]
      simp only [Bicategory.comp_whiskerLeft, hj, ← Bicategory.whiskerLeft_comp,
        ← Bicategory.comp_whiskerRight]
      simp only [Bicategory.associator_naturality_left, Bicategory.associator_naturality_middle,
        Bicategory.associator_naturality_right, Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id,
        Category.id_comp, Category.comp_id]
      simp only [Bicategory.associator_naturality_left_assoc,
        Bicategory.associator_naturality_middle_assoc,
        Bicategory.associator_naturality_right_assoc,
        Bicategory.associator_inv_naturality_left_assoc,
        Bicategory.associator_inv_naturality_middle_assoc,
        Bicategory.associator_inv_naturality_right_assoc,
        Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id,
        Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
        Bicategory.whisker_exchange, Bicategory.whisker_exchange_assoc,
        Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
        Bicategory.whiskerRightIso_inv, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, Category.id_comp, Category.comp_id, Bicategory.whiskerLeft_id,
        Bicategory.id_whiskerRight, Bicategory.whiskerRight_id, Bicategory.id_whiskerLeft]
      simp [Category.assoc]
      have htail : (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (𝟙 S.toSchPseudofunctor) ≫
              𝟙 S.toSchPseudofunctor)).inv ≫
          (Bicategory.associator (B := SchPseudofunctor.{u})
            (𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (𝟙 S.toSchPseudofunctor)))
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (𝟙 S.toSchPseudofunctor))
            (𝟙 S.toSchPseudofunctor)).inv =
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u})
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor))).hom ≫
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor))).inv ≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u})
            ((𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (𝟙 S.toSchPseudofunctor))) ≫
              TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
                (𝟙 S.toSchPseudofunctor))).inv := by
        bicategory
      rw [htail]
  have hgj : IsRepresentableWith (HoldsViaSome @Etale) (g ≫ j) :=
    isRepresentableWith_postcomp_of_equivalenceData hg j fstP h1 h2
  have hiso : ach ≅ g ≫ j := by
    refine TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} f (𝟙 S.toSchPseudofunctor) ?_ ?_ ?_
    · exact TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f
        (𝟙 S.toSchPseudofunctor) _ _ _ ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (f := g)).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g h1.symm ≪≫ (α_ _ _ _).symm
    · exact TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f
        (𝟙 S.toSchPseudofunctor) _ _ _ ≪≫
        Bicategory.whiskerLeftIso _
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f
            (𝟙 S.toSchPseudofunctor) _ _ _).symm ≪≫ (α_ _ _ _).symm
    · have hachW := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} f
        (𝟙 S.toSchPseudofunctor) g (g.vcomp f)
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm
      have hjW := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} f
        (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) f
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f) ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).symm)
      dsimp only [ach, j, h1]
      simp only [Bicategory.comp_whiskerLeft, hachW, hjW, ← Bicategory.whiskerLeft_comp,
        ← Bicategory.comp_whiskerRight, Iso.trans_hom, Iso.symm_hom,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.inv_hom_id,
        Iso.hom_inv_id]
      simp only [Bicategory.associator_naturality_left, Bicategory.associator_naturality_middle,
        Bicategory.associator_naturality_right, Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id,
        Category.id_comp, Category.comp_id]
      simp only [Bicategory.associator_naturality_left_assoc,
        Bicategory.associator_naturality_middle_assoc,
        Bicategory.associator_naturality_right_assoc,
        Bicategory.associator_inv_naturality_left_assoc,
        Bicategory.associator_inv_naturality_middle_assoc,
        Bicategory.associator_inv_naturality_right_assoc,
        Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id,
        Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
        Bicategory.whisker_exchange, Bicategory.whisker_exchange_assoc,
        Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
        Bicategory.whiskerRightIso_inv, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, Category.id_comp, Category.comp_id, Bicategory.whiskerLeft_id,
        Bicategory.id_whiskerRight, Bicategory.whiskerRight_id, Bicategory.id_whiskerLeft]
      simp [Category.assoc]
  have hach : IsRepresentableWith (HoldsViaSome @Etale) ach :=
    isRepresentableWith_of_iso hiso.symm hgj
  let hgach : ach ≫ sndP ≅ g.vcomp f :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (𝟙 S.toSchPseudofunctor) _ _ _
  let π' := relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) B.base n
  let α' := relativeCechSourceAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
    (stackIdentity_isRepresentable Y) B.source n
  let cellB := relativeCechSquareSourceAugmentationCell hS hY.isAlgebraicStack
    (𝟙 S.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable Y)
    (g.vcomp f) (g.vcomp f)
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm)
    B.base B.source B.chartMap B.chartComm n
  let d'H := HodgeAtoms.Stack.ofPresheafHom
    ((relativeCechSquareSourceMap hS hY.isAlgebraicStack (𝟙 S.toSchPseudofunctor)
      (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable S)
      (stackIdentity_isRepresentable Y) (g.vcomp f) (g.vcomp f)
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm)
      B.base B.source B.chartMap B.chartComm).app n).hom
  let rB := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (g.vcomp f) π' α' d'H cellB.symm
  have hcompat : (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (g.vcomp f) π'
        α' d'H cellB.symm).hom ▷ (g.vcomp f) ≫ cellB.inv =
      (Bicategory.associator (B := SchPseudofunctor.{u}) rB
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.vcomp f) π') (g.vcomp f)).hom ≫
      rB ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (g.vcomp f) π').hom ≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) rB
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.vcomp f) π') π').inv ≫
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (g.vcomp f) π'
        α' d'H cellB.symm).hom ▷ π' := by
    dsimp only [rB]
    rw [TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom]
    simp
  have hrB : IsRepresentableWith (HoldsViaSome @Etale) rB :=
    relativeDmCotangentPresentation_cechSourceMap_reprEtale hY.isAlgebraicStack hS B n rB
      _ _ hcompat
  let erB₁ := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (g.vcomp f) π' α' d'H
    cellB.symm
  let erB₂ := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (g.vcomp f) π' α' d'H
    cellB.symm
  have hB : erB₁.hom ▷ (g.vcomp f) ≫ cellB.inv =
      (Bicategory.associator (B := SchPseudofunctor.{u}) rB
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.vcomp f) π') (g.vcomp f)).hom ≫
      rB ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (g.vcomp f) π').hom ≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) rB
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.vcomp f) π') π').inv ≫
      erB₂.hom ▷ π' := by
    have hzW : rB ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (g.vcomp f) π').hom =
        (α_ rB (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.vcomp f) π')
          (g.vcomp f)).inv ≫
        erB₁.hom ▷ (g.vcomp f) ≫ cellB.inv ≫ erB₂.inv ▷ π' ≫
        (α_ rB (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.vcomp f) π') π').hom := by
      dsimp only [rB, erB₁, erB₂]
      rw [TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom]
      simp
    have h2 : (α_ rB (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.vcomp f) π')
          (g.vcomp f)).hom ≫
        rB ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (g.vcomp f) π').hom ≫
        (α_ rB (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.vcomp f) π') π').inv =
        erB₁.hom ▷ (g.vcomp f) ≫ cellB.inv ≫ erB₂.inv ▷ π' := by
      rw [hzW]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
        Iso.inv_hom_id, Category.id_comp, Category.comp_id]
    calc erB₁.hom ▷ (g.vcomp f) ≫ cellB.inv
        = (erB₁.hom ▷ (g.vcomp f) ≫ cellB.inv ≫ erB₂.inv ▷ π') ≫ erB₂.hom ▷ π' := by
          simp only [Category.assoc, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
            Bicategory.id_whiskerRight, Category.comp_id]
          rw [Category.comp_id]
      _ = (α_ rB (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.vcomp f) π')
            (g.vcomp f)).hom ≫
          rB ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (g.vcomp f) π').hom ≫
          (α_ rB (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.vcomp f) π') π').inv ≫
          erB₂.hom ▷ π' := by
          rw [← h2]
          simp only [Category.assoc]
  obtain ⟨rA, er1, er2, hrA, hrAComm⟩ :=
    cechSourceAugmentation_lift_etale hX.isAlgebraicStack hS A n
  obtain ⟨amap, hamap, ea1, ea2, hA⟩ :=
    relativeDmCotangentEtale_level_source hY hS ach hach hgach n rB hrB erB₁ erB₂ hB
  obtain ⟨c, hc, ec1, ec2, hC⟩ :=
    relativeDmCotangentEtale_level_target hX hS P n rA hrA er1 er2 hrAComm
  obtain ⟨e⟩ := relativeDmCotangentEtale_level_coherent hX hY hS P n hw amap c ea1
    ea2 ec1 ec2 hA hC
  exact isEtaleSpaceHom_of_stackMaps_repEtale _ amap c e hamap hc

end HodgeAtoms.Stack
