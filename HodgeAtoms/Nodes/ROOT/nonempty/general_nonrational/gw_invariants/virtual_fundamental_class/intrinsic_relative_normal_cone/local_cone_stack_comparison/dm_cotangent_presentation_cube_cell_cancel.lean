module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
public import Mathlib.CategoryTheory.Whiskering

import Mathlib.CategoryTheory.CommSq

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf

universe u

private theorem ringedCompGeometricLObj_cancel
    {C₁ C₂ C₃ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    [Category.{u + 1} C₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃}
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}}
    (f : RingedToposMorphism R₁ R₂) (g : RingedToposMorphism R₂ R₃)
    (X : Sheaf J₁ (Type (u + 1))) :
    (f.comp g).geometric.L.obj X = g.geometric.L.obj (f.geometric.L.obj X) := rfl

private theorem ringedCompGeometricLMap_cancel
    {C₁ C₂ C₃ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    [Category.{u + 1} C₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃}
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}}
    (f : RingedToposMorphism R₁ R₂) (g : RingedToposMorphism R₂ R₃)
    {X Y : Sheaf J₁ (Type (u + 1))} (φ : X ⟶ Y) :
    (f.comp g).geometric.L.map φ = g.geometric.L.map (f.geometric.L.map φ) := rfl

private theorem ringedCompGeometricL_cancel
    {C₁ C₂ C₃ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    [Category.{u + 1} C₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃}
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}}
    (f : RingedToposMorphism R₁ R₂) (g : RingedToposMorphism R₂ R₃) :
    (f.comp g).geometric.L = f.geometric.L ⋙ g.geometric.L := rfl

variable {CS CX₁ CX₂ CX₂s CX₁s CS₁b CS₂ CS₂b : Type (u + 1)}
  [SmallCategory CS] [SmallCategory CX₁] [SmallCategory CX₂] [SmallCategory CX₂s]
  [SmallCategory CX₁s] [SmallCategory CS₁b] [SmallCategory CS₂] [SmallCategory CS₂b]
  {JS : GrothendieckTopology CS} {JX₁ : GrothendieckTopology CX₁}
  {JX₂ : GrothendieckTopology CX₂} {JX₂s : GrothendieckTopology CX₂s}
  {JX₁s : GrothendieckTopology CX₁s} {JS₁b : GrothendieckTopology CS₁b}
  {JS₂ : GrothendieckTopology CS₂} {JS₂b : GrothendieckTopology CS₂b}
  {RS : Sheaf JS CommRingCat.{u + 1}} {RX₁ : Sheaf JX₁ CommRingCat.{u + 1}}
  {RX₂ : Sheaf JX₂ CommRingCat.{u + 1}} {RX₂s : Sheaf JX₂s CommRingCat.{u + 1}}
  {RX₁s : Sheaf JX₁s CommRingCat.{u + 1}} {RS₁b : Sheaf JS₁b CommRingCat.{u + 1}}
  {RS₂ : Sheaf JS₂ CommRingCat.{u + 1}} {RS₂b : Sheaf JS₂b CommRingCat.{u + 1}}
  {G1 : RingedToposMorphism RS RX₁} {HX : RingedToposMorphism RX₁ RX₂}
  {E2 : RingedToposMorphism RX₂ RX₂s} {E1 : RingedToposMorphism RX₁ RX₁s}
  {E1' : RingedToposMorphism RS RS₁b} {D1 : RingedToposMorphism RS₁b RX₁s}
  {Pp : RingedToposMorphism RX₁s RX₂s} {PL PR : RingedToposMorphism RS₁b RX₂s}
  {Qq : RingedToposMorphism RS₁b RS₂b} {D2 : RingedToposMorphism RS₂b RX₂s}
  {G2 : RingedToposMorphism RS₂ RX₂} {E2' : RingedToposMorphism RS₂ RS₂b}
  {HS : RingedToposMorphism RS RS₂} {I1 I2 : RingedToposMorphism RS RX₂}

/-- Generic cancellation for the ringed-topos cube: over abstract ringed
topos morphisms and invertible 2-morphisms between them, if the two
comparison composites agree (`hcmp`, in the pasted seven-factor forms) and
the eqToIso components agree (`hEqF`), then the two resulting cube
composites agree at every object. This is the abstract form of the
pointwise step in `dmCotangentPresentationCubeCell_alpha_eq`. -/
@[blueprint "dm_cotangent_presentation_cube_cell_cancel"]
theorem dmCotangentPresentationCubeCell_cancel
    {δ₂ : RingedToposMorphism.Iso (E2'.comp D2) (G2.comp E2)}
    {c1 : RingedToposMorphism.Iso I1 (G1.comp HX)}
    {tc : RingedToposMorphism.Iso I1 I2}
    {c2 : RingedToposMorphism.Iso I2 (HS.comp G2)}
    {σL : RingedToposMorphism.Iso PL (D1.comp Pp)}
    {σR : RingedToposMorphism.Iso PR (Qq.comp D2)}
    {δ₁ : RingedToposMorphism.Iso (E1'.comp D1) (G1.comp E1)}
    {eX : RingedToposMorphism.Iso (E1.comp Pp) (HX.comp E2)}
    {eS : RingedToposMorphism.Iso (E1'.comp Qq) (HS.comp E2')}
    {eqv : (E1'.comp PR).geometric.L ≅ (E1'.comp PL).geometric.L}
    {eq2 : PL.geometric.L ≅ PR.geometric.L}
    (F : Sheaf JS (Type (u + 1)))
    (hEqF : eqv.inv.app F = eq2.hom.app (E1'.geometric.L.obj F))
    (hcmp : eqv ≪≫
        (Functor.isoWhiskerLeft E1'.geometric.L σL.toGeometricIso.alpha ≪≫
          (Functor.associator E1'.geometric.L D1.geometric.L Pp.geometric.L).symm ≪≫
          Functor.isoWhiskerRight δ₁.toGeometricIso.alpha Pp.geometric.L ≪≫
          Functor.associator G1.geometric.L E1.geometric.L Pp.geometric.L ≪≫
          Functor.isoWhiskerLeft G1.geometric.L eX.toGeometricIso.alpha ≪≫
          (Functor.associator G1.geometric.L HX.geometric.L E2.geometric.L).symm ≪≫
          Functor.isoWhiskerRight c1.toGeometricIso.alpha.symm E2.geometric.L) ≪≫
        Functor.isoWhiskerRight tc.toGeometricIso.alpha E2.geometric.L =
      Functor.isoWhiskerLeft E1'.geometric.L σR.toGeometricIso.alpha ≪≫
        (Functor.associator E1'.geometric.L Qq.geometric.L D2.geometric.L).symm ≪≫
        Functor.isoWhiskerRight eS.toGeometricIso.alpha D2.geometric.L ≪≫
        Functor.associator HS.geometric.L E2'.geometric.L D2.geometric.L ≪≫
        Functor.isoWhiskerLeft HS.geometric.L δ₂.toGeometricIso.alpha ≪≫
        (Functor.associator HS.geometric.L G2.geometric.L E2.geometric.L).symm ≪≫
        Functor.isoWhiskerRight c2.toGeometricIso.alpha.symm E2.geometric.L) :
    (Functor.isoWhiskerLeft G1.geometric.L (Iso.refl (HX.comp E2).geometric.L) ≪≫
        (Functor.associator G1.geometric.L HX.geometric.L E2.geometric.L).symm ≪≫
        Functor.isoWhiskerRight
          (c1.toGeometricIso.alpha.symm ≪≫ tc.toGeometricIso.alpha ≪≫
            c2.toGeometricIso.alpha) E2.geometric.L ≪≫
        Functor.associator HS.geometric.L G2.geometric.L E2.geometric.L ≪≫
        Functor.isoWhiskerLeft HS.geometric.L δ₂.toGeometricIso.alpha.symm ≪≫
        (Functor.associator HS.geometric.L E2'.geometric.L D2.geometric.L).symm ≪≫
        Functor.isoWhiskerRight (Iso.refl (HS.comp E2').geometric.L).symm
          D2.geometric.L).hom.app F =
      (Functor.isoWhiskerLeft G1.geometric.L eX.toGeometricIso.alpha.symm ≪≫
        (Functor.associator G1.geometric.L E1.geometric.L Pp.geometric.L).symm ≪≫
        Functor.isoWhiskerRight δ₁.toGeometricIso.alpha.symm Pp.geometric.L ≪≫
        Functor.associator E1'.geometric.L D1.geometric.L Pp.geometric.L ≪≫
        Functor.isoWhiskerLeft E1'.geometric.L
          (σL.toGeometricIso.alpha.symm ≪≫ eq2 ≪≫ σR.toGeometricIso.alpha) ≪≫
        (Functor.associator E1'.geometric.L Qq.geometric.L D2.geometric.L).symm ≪≫
        Functor.isoWhiskerRight eS.toGeometricIso.alpha.symm.symm
          D2.geometric.L).hom.app F := by
  have hcmpF := congrArg (fun i => i.hom.app F) hcmp
  let U : ((E1'.comp PR).geometric.L.obj F) ≅
      ((HX.comp E2).geometric.L.obj (G1.geometric.L.obj F)) :=
    eqv.app F ≪≫ σL.toGeometricIso.alpha.app (E1'.geometric.L.obj F) ≪≫
      Pp.geometric.L.mapIso (δ₁.toGeometricIso.alpha.app F) ≪≫
      eX.toGeometricIso.alpha.app (G1.geometric.L.obj F)
  let Z : (E2.geometric.L.obj (G2.geometric.L.obj (HS.geometric.L.obj F))) ≅
      (E2.geometric.L.obj (I2.geometric.L.obj F)) :=
    E2.geometric.L.mapIso (c2.toGeometricIso.alpha.symm.app F)
  let Z' : (D2.geometric.L.obj (E2'.geometric.L.obj (HS.geometric.L.obj F))) ≅
      (E2.geometric.L.obj (I2.geometric.L.obj F)) :=
    δ₂.toGeometricIso.alpha.app (HS.geometric.L.obj F) ≪≫ Z
  let V := E2.geometric.L.map (c1.toGeometricIso.alpha.inv.app F) ≫
    E2.geometric.L.map (tc.toGeometricIso.alpha.hom.app F)
  let W := σR.toGeometricIso.alpha.hom.app (E1'.geometric.L.obj F) ≫
    D2.geometric.L.map (eS.toGeometricIso.alpha.hom.app F)
  have hUV : U.hom ≫ V = W ≫ Z'.hom := by
    simp only [U, V, W, Z', Z, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.mapIso_inv, Iso.app_hom, NatTrans.comp_app, NatTrans.id_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id, Functor.map_id, Functor.map_comp,
      Category.assoc, ringedCompGeometricLObj_cancel,
      ringedCompGeometricLMap_cancel, ringedCompGeometricL_cancel] at hcmpF ⊢
    exact hcmpF
  have hsq : CommSq U.hom W V Z'.hom := ⟨hUV⟩
  have hgoal : V ≫ Z'.inv = U.inv ≫ W := (CommSq.horiz_inv hsq).w.symm
  simp only [U, V, W, Z', Z, hEqF, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, NatTrans.comp_app, NatTrans.id_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Functor.map_id, Functor.map_comp,
    Functor.comp_obj, Category.assoc, ringedCompGeometricLObj_cancel,
    ringedCompGeometricLMap_cancel, ringedCompGeometricL_cancel] at hgoal ⊢
  convert hgoal using 1
  · repeat erw [Iso.symm_hom]
    repeat erw [Iso.trans_hom]
    repeat erw [NatTrans.comp_app]
    repeat erw [CategoryTheory.Functor.map_id]
    repeat erw [Category.comp_id]
    repeat erw [Functor.map_comp]
    repeat erw [Iso.app_inv]
    repeat erw [Iso.symm_inv]
    repeat erw [hEqF]
    repeat erw [Category.assoc]
    repeat erw [Category.id_comp]
  · repeat erw [Iso.symm_hom]
    repeat erw [Iso.trans_hom]
    repeat erw [NatTrans.comp_app]
    repeat erw [CategoryTheory.Functor.map_id]
    repeat erw [Category.comp_id]
    repeat erw [Functor.map_comp]
    repeat erw [Iso.app_inv]
    repeat erw [Iso.symm_inv]
    repeat erw [hEqF]
    repeat erw [Category.assoc]
    repeat erw [Category.id_comp]
