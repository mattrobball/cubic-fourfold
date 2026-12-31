module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_target_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_chart_level_target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting_source

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The source level map to `X ×_S V'_n` obtained from `rB` and the étale chart `a`
is representable étale when the projections of `rB` identify its comparison cell
with the inverse augmentation cell of `B`. -/
@[blueprint "relative_dm_cotangent_chart_level_source"]
theorem relativeDmCotangentChart_level_source
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {V : Scheme.{u}} (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    {U : Scheme.{u}} (hU : IsDeligneMumford (schemeStack U))
    (hV : IsAlgebraicStack (schemeStack V))
    (a : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack f v))
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (g : U ⟶ V)
    (hg : @Iso ((schemeStack U).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor)
      (Bicategory.homCategory (schemeStack U).toSchPseudofunctor
        (schemeStack V).toSchPseudofunctor)
      (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v)) (schemeStackMap g))
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation (schemeStackMap g)}
    (P : RelativeDmCotangentPresentationMap (X := X) (S := S)
      (X' := schemeStack U) (S' := schemeStack V) A B
      (a.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)) v
      (Bicategory.associator (B := SchPseudofunctor.{u}) a (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a (twoFibreProductComm.{u, u + 1} f v) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) a (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) v).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hg v))
    (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idU : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idV : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdU := stackIdentity_isRepresentable (schemeStack U)
    let hIdS := stackIdentity_isRepresentable S
    let hIdV := stackIdentity_isRepresentable (schemeStack V)
    let gp := a.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) gp).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) gp).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) v).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) v).symm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap g)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap g)).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hU.isAlgebraicStack
      idX idU hIdX hIdU gp gp cellX A.source B.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hV idS idV hIdS hIdV v v cellS
      A.base B.base P.baseMap P.baseComm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hV hU.isAlgebraicStack idV idU
      hIdV hIdU (schemeStackMap g) (schemeStackMap g) cellF' B.base B.source B.chartMap B.chartComm
    let π := relativeCechSourceAugmentation hS idS hIdS A.base n
    let π' := relativeCechSourceAugmentation hV idV hIdV B.base n
    let cellB := relativeCechSquareSourceAugmentationCell hV hU.isAlgebraicStack
      idV idU hIdV hIdU (schemeStackMap g) (schemeStackMap g) cellF'
      B.base B.source B.chartMap B.chartComm n
    let β := relativeCechSourceAugmentation hU.isAlgebraicStack idU hIdU B.source n
    let δ := HodgeAtoms.Stack.ofPresheafHom (d'.app n).hom
    let ρA : (β ≫ gp) ≫ f ≅ δ ≫ (π'.vcomp v) :=
      Bicategory.associator (B := SchPseudofunctor.{u}) _ gp f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _
        (Bicategory.associator (B := SchPseudofunctor.{u}) a
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a
            (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v) ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) a
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) v).symm) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hg v) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) _ (schemeStackMap g) v).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cellB.symm v ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) _ π' v
    ∀ (rB : (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idU B.source.map)
          (fun m => (relativeCechAlgebraicSpaceModels hU.isAlgebraicStack idU hIdU B.source m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hU.isAlgebraicStack idU hIdU B.source m).1.2)).obj n)).toSchPseudofunctor ⟶
        (twoFibreProductStack (schemeStackMap g) π').toSchPseudofunctor)
      (hrB : IsRepresentableWith (HoldsViaSome @Etale) rB)
      (erB₁ : rB ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (schemeStackMap g) π' ≅ β)
      (erB₂ : rB ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeStackMap g) π' ≅ δ)
      (hB : erB₁.hom ▷ schemeStackMap g ≫ cellB.inv =
        (α_ rB (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (schemeStackMap g) π')
          (schemeStackMap g)).hom ≫
        rB ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (schemeStackMap g) π').hom ≫
        (α_ rB (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeStackMap g) π') π').inv ≫
        erB₂.hom ▷ π'),
      ∃ amap : (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idU B.source.map)
          (fun m => (relativeCechAlgebraicSpaceModels hU.isAlgebraicStack idU hIdU B.source m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hU.isAlgebraicStack idU hIdU B.source m).1.2)).obj n)).toSchPseudofunctor ⟶ (twoFibreProductStack f (π'.vcomp v)).toSchPseudofunctor,
        IsRepresentableWith (HoldsViaSome @Etale) amap ∧
        ∃ (ea1 : amap ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp v) ≅
          β ≫ gp)
          (ea2 : amap ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp v) ≅
          δ),
          ea1.hom ▷ f ≫ ρA.hom =
            (Bicategory.associator (B := SchPseudofunctor.{u}) amap
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp v)) f).hom ≫
            amap ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp v)).hom ≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) amap
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp v))
              (π'.vcomp v)).inv ≫ ea2.hom ▷ (π'.vcomp v) := by
  intro idX idU idS idV hIdX hIdU hIdS hIdV gp cellX cellS cellF cellF' p q d d' π π' cellB
    β δ ρA rB hrB erB₁ erB₂ hB
  let amap := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp v) (β ≫ gp) δ ρA
  have hamap : IsRepresentableWith (HoldsViaSome @Etale) amap := by
    let fst1 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (schemeStackMap g) π'
    let snd1 := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeStackMap g) π'
    let fst0 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v
    let snd0 := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v
    let fst2 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp v)
    let snd2 := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp v)
    let iso1 := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (schemeStackMap g) π'
    let iso0 := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v
    let iso2 := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp v)
    let hg' : a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅
        schemeStackMap g := hg
    let ρm : (fst1 ≫ a ≫ fst0) ≫ f ≅ snd1 ≫ (π'.vcomp v) :=
      ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (schemeStackMap g) π')
          (a ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) f) ≪≫
        Bicategory.whiskerLeftIso _
          ((α_ _ _ _) ≪≫
            Bicategory.whiskerLeftIso _
              (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f v)) ≪≫
        Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg' v) ≪≫
        (α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (schemeStackMap g) π') v ≪≫
        (α_ _ _ _))
    let mm := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp v)
      (fst1 ≫ a ≫ fst0) snd1 ρm
    have hXg : IsGroupoidValued X.toSchPseudofunctor := fun T => X.isGroupoid T
    have hVg' : IsGroupoidValued
        (ofAlgSpace ((strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idV B.base.map)
            (fun m => (relativeCechAlgebraicSpaceModels hV idV hIdV B.base m).1.1)
            (fun m => (relativeCechAlgebraicSpaceModels hV idV hIdV B.base m).1.2)).obj
          n)).toSchPseudofunctor :=
      fun T => (ofAlgSpace _).isGroupoid T
    have hm : IsRepresentableWith (HoldsViaSome @Etale) mm :=
      cechLevelLift_repEtale π' a ha hg' hXg hVg'
    have hcRep : IsRepresentableWith (HoldsViaSome @Etale) (rB.vcomp mm) :=
      compositionRepresentableEtale rB mm hrB hm
    have hzW : rB ◁ iso1.hom = (α_ rB fst1 (schemeStackMap g)).inv ≫
        erB₁.hom ▷ schemeStackMap g ≫ cellB.inv ≫ erB₂.inv ▷ π' ≫
        (α_ rB snd1 π').hom := by
      have h2 : (α_ rB fst1 (schemeStackMap g)).hom ≫ rB ◁ iso1.hom ≫
            (α_ rB snd1 π').inv = erB₁.hom ▷ schemeStackMap g ≫ cellB.inv ≫
            erB₂.inv ▷ π' := by
        have h3 := congrArg (· ≫ erB₂.inv ▷ π') hB.symm
        simpa only [Category.assoc, ← Bicategory.comp_whiskerRight, Iso.hom_inv_id,
          Bicategory.id_whiskerRight, Category.comp_id] using h3
      calc rB ◁ iso1.hom = (α_ rB fst1 (schemeStackMap g)).inv ≫
              ((α_ rB fst1 (schemeStackMap g)).hom ≫ rB ◁ iso1.hom ≫
                (α_ rB snd1 π').inv) ≫ (α_ rB snd1 π').hom := by
            simp only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id,
              Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
              Category.id_comp, Category.comp_id]
        _ = (α_ rB fst1 (schemeStackMap g)).inv ≫
              erB₁.hom ▷ schemeStackMap g ≫ cellB.inv ≫ erB₂.inv ▷ π' ≫
              (α_ rB snd1 π').hom := by
            rw [h2]; simp only [Category.assoc]
    let e1c : (rB ≫ mm) ≫ fst2 ≅ β ≫ gp :=
      (α_ rB mm fst2) ≪≫
        Bicategory.whiskerLeftIso rB
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp v)
            (fst1 ≫ a ≫ fst0) snd1 ρm) ≪≫
        (α_ rB fst1 (a ≫ fst0)).symm ≪≫
        Bicategory.whiskerRightIso erB₁ (a ≫ fst0)
    let e2c : (rB ≫ mm) ≫ snd2 ≅ δ :=
      (α_ rB mm snd2) ≪≫
        Bicategory.whiskerLeftIso rB
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp v)
            (fst1 ≫ a ≫ fst0) snd1 ρm) ≪≫
        erB₂
    let ecfst : amap ≫ fst2 ≅ (rB ≫ mm) ≫ fst2 :=
      TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp v) (β ≫ gp) δ ρA ≪≫
        e1c.symm
    let ecsnd : amap ≫ snd2 ≅ (rB ≫ mm) ≫ snd2 :=
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp v) (β ≫ gp) δ ρA ≪≫
        e2c.symm
    have hiso : amap ≅ rB ≫ mm :=
      TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} f (π'.vcomp v) ecfst ecsnd
        (relativeDmCotangent_pasting_source (fstP := fst1) (sndP := snd1) (g1 := schemeStackMap g) (π' := π')
          (fstT := fst2) (sndT := snd2) (f := f) (v := v)
          (fstQ := fst0) (sndQ := snd0) (ach := a)
          (rB := rB) (mm := mm) (c := amap)
          (isoP := iso1) (isoT := iso2) (isoQ := iso0)
          (β := β) (δ := δ) (cellB := cellB) (er1 := erB₁) (er2 := erB₂) (hg2 := hg')
          (mmF := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp v)
            (fst1 ≫ a ≫ fst0) snd1 ρm)
          (mmS := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp v)
            (fst1 ≫ a ≫ fst0) snd1 ρm)
          (cF := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp v)
            (β ≫ gp) δ ρA)
          (cS := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp v)
            (β ≫ gp) δ ρA)
          (ecfst := ecfst) (ecsnd := ecsnd) (θmm := ρm) (θc := ρA)
          (hzW := hzW)
          (hmW := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u}
            f (π'.vcomp v) (fst1 ≫ a ≫ fst0) snd1 ρm)
          (hcW := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u}
            f (π'.vcomp v) (β ≫ gp) δ ρA)
          (hecfst := rfl) (hecSnd := rfl) (hθmm := rfl)
          (hθc := rfl))
    exact isRepresentableWith_of_iso hiso.symm hcRep
  refine ⟨amap, hamap, TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _,
    TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _, ?_⟩
  dsimp only [amap]
  rw [TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  simp

end HodgeAtoms.Stack
