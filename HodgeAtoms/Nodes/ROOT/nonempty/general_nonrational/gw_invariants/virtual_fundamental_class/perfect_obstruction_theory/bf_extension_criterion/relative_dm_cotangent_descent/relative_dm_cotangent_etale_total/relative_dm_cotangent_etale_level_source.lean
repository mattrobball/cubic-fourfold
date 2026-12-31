module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_chart_level_target.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting_source

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The source level map to `X ×_S V'_n` obtained from `rB` and the graph
`ach` of the representable étale map `g` is representable étale when the
projections of `rB` identify its comparison cell with the inverse
augmentation cell of `B`. -/
@[blueprint "relative_dm_cotangent_etale_level_source"]
theorem relativeDmCotangentEtale_level_source
    {X Y S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom Y X}
    (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack S)
    (ach : Y.toSchPseudofunctor ⟶
      (twoFibreProductStack f (𝟙 S.toSchPseudofunctor)).toSchPseudofunctor)
    (hach : IsRepresentableWith (HoldsViaSome @Etale) ach)
    (hgach : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
        (𝟙 S.toSchPseudofunctor) ≅ g.vcomp f)
    {B : RelativeDmCotangentPresentation (g.vcomp f)} (n : SemiSimplexCategoryᵒᵖ) :
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdY := stackIdentity_isRepresentable Y
    let hIdS := stackIdentity_isRepresentable S
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm
    let d' := relativeCechSquareSourceMap hS hY.isAlgebraicStack idS idY
      hIdS hIdY (g.vcomp f) (g.vcomp f) cellF' B.base B.source B.chartMap B.chartComm
    let π' := relativeCechSourceAugmentation hS idS hIdS B.base n
    let cellB := relativeCechSquareSourceAugmentationCell hS hY.isAlgebraicStack
      idS idY hIdS hIdY (g.vcomp f) (g.vcomp f) cellF'
      B.base B.source B.chartMap B.chartComm n
    let β := relativeCechSourceAugmentation hY.isAlgebraicStack idY hIdY B.source n
    let δ := HodgeAtoms.Stack.ofPresheafHom (d'.app n).hom
    let gp_ := ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
      (𝟙 S.toSchPseudofunctor)
    let ρA : (β ≫ gp_) ≫ f ≅ δ ≫ (π'.vcomp (𝟙 S.toSchPseudofunctor)) :=
      Bicategory.associator (B := SchPseudofunctor.{u}) _ gp_ f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _
        (Bicategory.associator (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor)) f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor)) ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
              (𝟙 S.toSchPseudofunctor)) (𝟙 S.toSchPseudofunctor)).symm) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hgach
          (𝟙 S.toSchPseudofunctor)) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) _ (g.vcomp f)
        (𝟙 S.toSchPseudofunctor)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cellB.symm
        (𝟙 S.toSchPseudofunctor) ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) _ π'
        (𝟙 S.toSchPseudofunctor)
    ∀ (rB : (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idY B.source.map)
          (fun m => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY B.source m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY B.source m).1.2)).obj n)).toSchPseudofunctor ⟶
        (twoFibreProductStack (g.vcomp f) π').toSchPseudofunctor)
      (hrB : IsRepresentableWith (HoldsViaSome @Etale) rB)
      (erB₁ : rB ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.vcomp f) π' ≅ β)
      (erB₂ : rB ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.vcomp f) π' ≅ δ)
      (hB : erB₁.hom ▷ (g.vcomp f) ≫ cellB.inv =
        (α_ rB (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.vcomp f) π')
          (g.vcomp f)).hom ≫
        rB ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (g.vcomp f) π').hom ≫
        (α_ rB (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.vcomp f) π') π').inv ≫
        erB₂.hom ▷ π'),
      ∃ amap : (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idY B.source.map)
          (fun m => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY B.source m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hY.isAlgebraicStack idY hIdY B.source m).1.2)).obj n)).toSchPseudofunctor ⟶ (twoFibreProductStack f (π'.vcomp (𝟙 S.toSchPseudofunctor))).toSchPseudofunctor,
        IsRepresentableWith (HoldsViaSome @Etale) amap ∧
        ∃ (ea1 : amap ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) ≅
          β ≫ gp_)
          (ea2 : amap ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) ≅
          δ),
          ea1.hom ▷ f ≫ ρA.hom =
            (Bicategory.associator (B := SchPseudofunctor.{u}) amap
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))) f).hom ≫
            amap ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))).hom ≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) amap
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)))
              (π'.vcomp (𝟙 S.toSchPseudofunctor))).inv ≫ ea2.hom ▷ (π'.vcomp (𝟙 S.toSchPseudofunctor)) := by
  intro idY idS hIdY hIdS cellF' d' π' cellB β δ gp_ ρA rB hrB erB₁ erB₂ hB
  let amap := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) (β ≫ gp_) δ ρA
  have hamap : IsRepresentableWith (HoldsViaSome @Etale) amap := by
    let fst1 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.vcomp f) π'
    let snd1 := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.vcomp f) π'
    let fst0 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
    let snd0 := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
    let fst2 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
    let snd2 := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
    let iso1 := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (g.vcomp f) π'
    let iso0 := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (𝟙 S.toSchPseudofunctor)
    let iso2 := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
    let hg' : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
        (𝟙 S.toSchPseudofunctor) ≅ g.vcomp f := hgach
    let ρm : (fst1 ≫ ach ≫ fst0) ≫ f ≅ snd1 ≫ (π'.vcomp (𝟙 S.toSchPseudofunctor)) :=
      ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.vcomp f) π')
          (ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
            (𝟙 S.toSchPseudofunctor)) f) ≪≫
        Bicategory.whiskerLeftIso _
          ((α_ _ _ _) ≪≫
            Bicategory.whiskerLeftIso _
              (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f
                (𝟙 S.toSchPseudofunctor))) ≪≫
        Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg'
          (𝟙 S.toSchPseudofunctor)) ≪≫
        (α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (g.vcomp f) π')
          (𝟙 S.toSchPseudofunctor) ≪≫
        (α_ _ _ _))
    let mm := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
      (fst1 ≫ ach ≫ fst0) snd1 ρm
    have hXg : IsGroupoidValued X.toSchPseudofunctor := fun T => X.isGroupoid T
    have hVg' : IsGroupoidValued
        (ofAlgSpace ((strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idS B.base.map)
            (fun m => (relativeCechAlgebraicSpaceModels hS idS hIdS B.base m).1.1)
            (fun m => (relativeCechAlgebraicSpaceModels hS idS hIdS B.base m).1.2)).obj
          n)).toSchPseudofunctor :=
      fun T => (ofAlgSpace _).isGroupoid T
    have hm : IsRepresentableWith (HoldsViaSome @Etale) mm :=
      cechLevelLift_repEtale π' ach hach hg' hXg hVg'
    have hcRep : IsRepresentableWith (HoldsViaSome @Etale) (rB.vcomp mm) :=
      compositionRepresentableEtale rB mm hrB hm
    have hzW : rB ◁ iso1.hom = (α_ rB fst1 (g.vcomp f)).inv ≫
        erB₁.hom ▷ (g.vcomp f) ≫ cellB.inv ≫ erB₂.inv ▷ π' ≫
        (α_ rB snd1 π').hom := by
      have h2 : (α_ rB fst1 (g.vcomp f)).hom ≫ rB ◁ iso1.hom ≫
            (α_ rB snd1 π').inv = erB₁.hom ▷ (g.vcomp f) ≫ cellB.inv ≫
            erB₂.inv ▷ π' := by
        have h3 := congrArg (· ≫ erB₂.inv ▷ π') hB.symm
        simpa only [Category.assoc, ← Bicategory.comp_whiskerRight, Iso.hom_inv_id,
          Bicategory.id_whiskerRight, Category.comp_id] using h3
      calc rB ◁ iso1.hom = (α_ rB fst1 (g.vcomp f)).inv ≫
              ((α_ rB fst1 (g.vcomp f)).hom ≫ rB ◁ iso1.hom ≫
                (α_ rB snd1 π').inv) ≫ (α_ rB snd1 π').hom := by
            simp only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id,
              Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
              Category.id_comp, Category.comp_id]
        _ = (α_ rB fst1 (g.vcomp f)).inv ≫
              erB₁.hom ▷ (g.vcomp f) ≫ cellB.inv ≫ erB₂.inv ▷ π' ≫
              (α_ rB snd1 π').hom := by
            rw [h2]; simp only [Category.assoc]
    let e1c : (rB ≫ mm) ≫ fst2 ≅ β ≫ gp_ :=
      (α_ rB mm fst2) ≪≫
        Bicategory.whiskerLeftIso rB
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
            (fst1 ≫ ach ≫ fst0) snd1 ρm) ≪≫
        (α_ rB fst1 (ach ≫ fst0)).symm ≪≫
        Bicategory.whiskerRightIso erB₁ (ach ≫ fst0)
    let e2c : (rB ≫ mm) ≫ snd2 ≅ δ :=
      (α_ rB mm snd2) ≪≫
        Bicategory.whiskerLeftIso rB
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
            (fst1 ≫ ach ≫ fst0) snd1 ρm) ≪≫
        erB₂
    let ecfst : amap ≫ fst2 ≅ (rB ≫ mm) ≫ fst2 :=
      TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) (β ≫ gp_) δ ρA ≪≫
        e1c.symm
    let ecsnd : amap ≫ snd2 ≅ (rB ≫ mm) ≫ snd2 :=
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) (β ≫ gp_) δ ρA ≪≫
        e2c.symm
    have hiso : amap ≅ rB ≫ mm :=
      TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) ecfst ecsnd
        (relativeDmCotangent_pasting_source (fstP := fst1) (sndP := snd1) (g1 := g.vcomp f) (π' := π')
          (fstT := fst2) (sndT := snd2) (f := f) (v := 𝟙 S.toSchPseudofunctor)
          (fstQ := fst0) (sndQ := snd0) (ach := ach)
          (rB := rB) (mm := mm) (c := amap)
          (isoP := iso1) (isoT := iso2) (isoQ := iso0)
          (β := β) (δ := δ) (cellB := cellB) (er1 := erB₁) (er2 := erB₂) (hg2 := hg')
          (mmF := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
            (fst1 ≫ ach ≫ fst0) snd1 ρm)
          (mmS := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
            (fst1 ≫ ach ≫ fst0) snd1 ρm)
          (cF := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
            (β ≫ gp_) δ ρA)
          (cS := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
            (β ≫ gp_) δ ρA)
          (ecfst := ecfst) (ecsnd := ecsnd) (θmm := ρm) (θc := ρA)
          (hzW := hzW)
          (hmW := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u}
            f (π'.vcomp (𝟙 S.toSchPseudofunctor)) (fst1 ≫ ach ≫ fst0) snd1 ρm)
          (hcW := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u}
            f (π'.vcomp (𝟙 S.toSchPseudofunctor)) (β ≫ gp_) δ ρA)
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
