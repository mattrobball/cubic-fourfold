module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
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
/-- The source level map to `X ×_S V'_n` obtained from `rB` and the Cartesian chart
`X' → X ×_S S'` is representable étale when the projections of `rB` identify its
comparison cell with the inverse augmentation cell of `A'`. -/
@[blueprint "relative_dm_cotangent_flat_level_source"]
theorem relativeDmCotangentFlat_level_source
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (hX : IsAlgebraicStack X) (hX' : IsAlgebraicStack X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (hach : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h g f' e))
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base A'.base P.baseMap P.baseComm
    let d := relativeCechSquareSourceMap hS hX idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS' hX' idS' idX'
      hIdS' hIdX' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
    let π := relativeCechSourceAugmentation hS idS hIdS A.base n
    let π' := relativeCechSourceAugmentation hS' idS' hIdS' A'.base n
    let cellB := relativeCechSquareSourceAugmentationCell hS' hX'
      idS' idX' hIdS' hIdX' f' f' cellF'
      A'.base A'.source A'.chartMap A'.chartComm n
    let β := relativeCechSourceAugmentation hX' idX' hIdX' A'.source n
    let δ := HodgeAtoms.Stack.ofPresheafHom (d'.app n).hom
    let ρA : (β ≫ g) ≫ f ≅ δ ≫ (π'.vcomp h) :=
      Bicategory.associator (B := SchPseudofunctor.{u}) _ g f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ e ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) _ f' h).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cellB.symm h ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) _ π' h
    ∀ (rB : (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX' A'.source.map)
          (fun m => (relativeCechAlgebraicSpaceModels hX' idX' hIdX' A'.source m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hX' idX' hIdX' A'.source m).1.2)).obj n)).toSchPseudofunctor ⟶
        (twoFibreProductStack f' π').toSchPseudofunctor)
      (hrB : IsRepresentableWith (HoldsViaSome @Etale) rB)
      (erB₁ : rB ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' π' ≅ β)
      (erB₂ : rB ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' π' ≅ δ)
      (hB : erB₁.hom ▷ f' ≫ cellB.inv =
        (Bicategory.associator (B := SchPseudofunctor.{u}) rB
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' π') f').hom ≫
        rB ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f' π').hom ≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) rB
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' π') π').inv ≫
        erB₂.hom ▷ π'),
      ∃ amap : (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX' A'.source.map)
          (fun m => (relativeCechAlgebraicSpaceModels hX' idX' hIdX' A'.source m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hX' idX' hIdX' A'.source m).1.2)).obj n)).toSchPseudofunctor ⟶ (twoFibreProductStack f (π'.vcomp h)).toSchPseudofunctor,
        IsRepresentableWith (HoldsViaSome @Etale) amap ∧
        ∃ (ea1 : amap ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp h) ≅
          β ≫ g)
          (ea2 : amap ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp h) ≅
          δ),
          ea1.hom ▷ f ≫ ρA.hom =
            (Bicategory.associator (B := SchPseudofunctor.{u}) amap
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp h)) f).hom ≫
            amap ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp h)).hom ≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) amap
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp h))
              (π'.vcomp h)).inv ≫ ea2.hom ▷ (π'.vcomp h) := by
  intro idX idX' idS idS' hIdX hIdX' hIdS hIdS' cellX cellS cellF cellF'
    q d d' π π' cellB β δ ρA rB hrB erB₁ erB₂ hB
  let ach : X'.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f h :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h g f' e
  let hg1 : ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h ≅ g :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f h g f' e
  let hg2 : ach ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h ≅ f' :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f h g f' e
  let θc : (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) ≫ f ≅
      δ ≫ (π'.vcomp h) :=
    (Bicategory.associator (B := SchPseudofunctor.{u}) β
        (ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) f) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) β
        ((Bicategory.associator (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) f) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f h) ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) ach
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h) h).symm) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) β
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hg2 h) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) β f' h).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cellB.symm h ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) δ π' h
  let amap := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp h)
    (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc
  have hamap : IsRepresentableWith (HoldsViaSome @Etale) amap := by
    let fst1 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f') π'
    let snd1 := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f') π'
    let fst0 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h
    let snd0 := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h
    let fst2 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp h)
    let snd2 := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp h)
    let iso1 := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (f') π'
    let iso0 := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f h
    let iso2 := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp h)
    let ρm : (fst1 ≫ ach ≫ fst0) ≫ f ≅ snd1 ≫ (π'.vcomp h) :=
      ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f') π')
          (ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) f) ≪≫
        Bicategory.whiskerLeftIso _
          ((α_ _ _ _) ≪≫
            Bicategory.whiskerLeftIso _
              (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f h)) ≪≫
        Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso hg2 h) ≪≫
        (α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (f') π') h ≪≫
        (α_ _ _ _))
    let mm := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp h)
      (fst1 ≫ ach ≫ fst0) snd1 ρm
    have hXg : IsGroupoidValued X.toSchPseudofunctor := fun T => X.isGroupoid T
    have hVg' : IsGroupoidValued
        (ofAlgSpace ((strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idS' A'.base.map)
            (fun m => (relativeCechAlgebraicSpaceModels hS' idS' hIdS' A'.base m).1.1)
            (fun m => (relativeCechAlgebraicSpaceModels hS' idS' hIdS' A'.base m).1.2)).obj
          n)).toSchPseudofunctor :=
      fun T => (ofAlgSpace _).isGroupoid T
    have hm : IsRepresentableWith (HoldsViaSome @Etale) mm :=
      cechLevelLift_repEtale π' ach hach hg2 hXg hVg'
    have hcRep : IsRepresentableWith (HoldsViaSome @Etale) (rB.vcomp mm) :=
      compositionRepresentableEtale rB mm hrB hm
    have hzW : rB ◁ iso1.hom = (α_ rB fst1 (f')).inv ≫
        erB₁.hom ▷ f' ≫ cellB.inv ≫ erB₂.inv ▷ π' ≫
        (α_ rB snd1 π').hom := by
      have h2 : (α_ rB fst1 (f')).hom ≫ rB ◁ iso1.hom ≫
            (α_ rB snd1 π').inv = erB₁.hom ▷ f' ≫ cellB.inv ≫
            erB₂.inv ▷ π' := by
        have h3 := congrArg (· ≫ erB₂.inv ▷ π') hB.symm
        simpa only [Category.assoc, ← Bicategory.comp_whiskerRight, Iso.hom_inv_id,
          Bicategory.id_whiskerRight, Category.comp_id] using h3
      calc rB ◁ iso1.hom = (α_ rB fst1 (f')).inv ≫
              ((α_ rB fst1 (f')).hom ≫ rB ◁ iso1.hom ≫
                (α_ rB snd1 π').inv) ≫ (α_ rB snd1 π').hom := by
            simp only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id,
              Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
              Category.id_comp, Category.comp_id]
        _ = (α_ rB fst1 (f')).inv ≫
              erB₁.hom ▷ f' ≫ cellB.inv ≫ erB₂.inv ▷ π' ≫
              (α_ rB snd1 π').hom := by
            rw [h2]; simp only [Category.assoc]
    let e1c : (rB ≫ mm) ≫ fst2 ≅ β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h :=
      (α_ rB mm fst2) ≪≫
        Bicategory.whiskerLeftIso rB
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp h)
            (fst1 ≫ ach ≫ fst0) snd1 ρm) ≪≫
        (α_ rB fst1 (ach ≫ fst0)).symm ≪≫
        Bicategory.whiskerRightIso erB₁ (ach ≫ fst0)
    let e2c : (rB ≫ mm) ≫ snd2 ≅ δ :=
      (α_ rB mm snd2) ≪≫
        Bicategory.whiskerLeftIso rB
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp h)
            (fst1 ≫ ach ≫ fst0) snd1 ρm) ≪≫
        erB₂
    let ecfst : amap ≫ fst2 ≅ (rB ≫ mm) ≫ fst2 :=
      TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp h) (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc ≪≫
        e1c.symm
    let ecsnd : amap ≫ snd2 ≅ (rB ≫ mm) ≫ snd2 :=
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp h) (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc ≪≫
        e2c.symm
    have hiso : amap ≅ rB ≫ mm :=
      TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} f (π'.vcomp h) ecfst ecsnd
        (relativeDmCotangent_pasting_source (fstP := fst1) (sndP := snd1) (g1 := f') (π' := π')
          (fstT := fst2) (sndT := snd2) (f := f) (v := h)
          (fstQ := fst0) (sndQ := snd0) (ach := ach)
          (rB := rB) (mm := mm) (c := amap)
          (isoP := iso1) (isoT := iso2) (isoQ := iso0)
          (β := β) (δ := δ) (cellB := cellB) (er1 := erB₁) (er2 := erB₂) (hg2 := hg2)
          (mmF := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp h)
            (fst1 ≫ ach ≫ fst0) snd1 ρm)
          (mmS := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp h)
            (fst1 ≫ ach ≫ fst0) snd1 ρm)
          (cF := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp h)
            (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc)
          (cS := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp h)
            (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc)
          (ecfst := ecfst) (ecsnd := ecsnd) (θmm := ρm) (θc := θc)
          (hzW := hzW)
          (hmW := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u}
            f (π'.vcomp h) (fst1 ≫ ach ≫ fst0) snd1 ρm)
          (hcW := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u}
            f (π'.vcomp h) (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc)
          (hecfst := rfl) (hecSnd := rfl) (hθmm := rfl)
          (hθc := rfl))
    exact isRepresentableWith_of_iso hiso.symm hcRep
  have key : (hg1.hom ▷ f) ≫ e.hom =
      (Bicategory.associator (B := SchPseudofunctor.{u}) ach
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) f).hom ≫
      ach ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f h).hom ≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) ach
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h) h).inv ≫
        (hg2.hom ▷ h) := by
    have k' : ach ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f h).hom =
        (Bicategory.associator (B := SchPseudofunctor.{u}) ach
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) f).inv ≫
        (hg1.hom ▷ f) ≫ e.hom ≫ (hg2.inv ▷ h) ≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) ach
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h) h).hom :=
      TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom f h g f' e
    rw [← cancel_epi ((Bicategory.associator (B := SchPseudofunctor.{u}) ach
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) f).inv)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Category.id_comp]
    rw [k']
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      ← Bicategory.comp_whiskerRight, Iso.inv_hom_id, Bicategory.id_whiskerRight,
      Category.comp_id]
  have hρ : (β ◁ hg1.hom) ▷ f ≫ ρA.hom = θc.hom := by
    have step1 : (β ◁ hg1.hom) ▷ f ≫ ρA.hom =
        (Bicategory.associator (B := SchPseudofunctor.{u}) β
          (ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) f).hom ≫
        β ◁ ((hg1.hom ▷ f) ≫ e.hom) ≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) β f' h).inv ≫
          cellB.inv ▷ h ≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) δ π' h).hom := by
      dsimp only [ρA]
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
      bicategory
    rw [step1, key]
    dsimp only [θc]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  refine ⟨amap, hamap,
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp h)
        (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) β hg1,
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp h)
      (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc, ?_⟩
  have hfin : (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp h)
        (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc).hom ▷ f ≫
      θc.hom =
      (Bicategory.associator (B := SchPseudofunctor.{u}) amap
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp h)) f).hom ≫
      amap ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp h)).hom ≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) amap
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp h))
          (π'.vcomp h)).inv ≫
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp h)
          (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc).hom ▷
          (π'.vcomp h) := by
    dsimp only [amap]
    rw [TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    simp
  calc ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp h)
          (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) β hg1).hom ▷ f) ≫
      ρA.hom
      = (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp h)
          (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc).hom ▷ f ≫
        ((β ◁ hg1.hom) ▷ f ≫ ρA.hom) := by
        simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
          Bicategory.comp_whiskerRight, Category.assoc]
    _ = (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp h)
          (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc).hom ▷ f ≫
        θc.hom := by rw [hρ]
    _ = (Bicategory.associator (B := SchPseudofunctor.{u}) amap
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp h)) f).hom ≫
        amap ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp h)).hom ≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) amap
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp h))
            (π'.vcomp h)).inv ≫
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp h)
            (β ≫ ach ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) δ θc).hom ▷
            (π'.vcomp h) := hfin

end HodgeAtoms.Stack
