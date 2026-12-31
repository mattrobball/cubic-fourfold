module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement_public.relativeDmCotangentCommonRefinement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_lift_aug
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherent_fibre_compatible_iso
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace RelativeDmCotangentPresentationMap

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- Two lifts of the same square agree over the source and target stacks after a common
refinement of the primed presentation: the composites with the refinement lift, as a pair,
to the fibre product of the source atlas with itself over the source stack, and likewise
for the target atlases over the target stack, together with the chart map of the fibre products,
the chart 2-cell, and the augmentation equalities. This is the compatible augmented
homotopy datum for the two lifts; it is constructed from the canonical lifts and the
chart commutations of the lifts, not from arbitrary lifts with the same projections. -/
private theorem equalizingRefinementData1
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    (P1 P2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A A' g h e) :
        ∃ (B : RelativeDmCotangentPresentation f')
      (Q : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X') (S' := S')
        A' B (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
        ((Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').trans
          (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').symm))
      (hLeft : _)
      (hQFlat : AlgebraicGeometry.Flat Q.baseMap)
      (hQEtale : AlgebraicGeometry.Etale
        (CategoryTheory.Limits.pullback.lift Q.sourceMap B.chartMap Q.chartsComm))
      (R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
        A B g h e)
      (hR1 : R1 = (Q.comp P1).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
        e hLeft)
      (hR2 : R2 = (Q.comp P2).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
        e hLeft)
      (eX : SchemeMap R1.sourceMap ≫ A.source.map ≅ SchemeMap R2.sourceMap ≫ A.source.map)
      (heX : eX = R1.sourceComm.trans R2.sourceComm.symm)
      (eS : SchemeMap R1.baseMap ≫ A.base.map ≅ SchemeMap R2.baseMap ≫ A.base.map)
      (heS : eS = R1.baseComm.trans R2.baseComm.symm)
      (ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
        (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor)
      (hℓXdef : ℓX = TauCeti.Stack.twoFiberProduct.lift A.source.map A.source.map
        (SchemeMap R1.sourceMap) (SchemeMap R2.sourceMap) eX)
      (ℓS : (schemeStack B.base.U).toSchPseudofunctor ⟶
        (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
      (hℓSdef : ℓS = TauCeti.Stack.twoFiberProduct.lift A.base.map A.base.map
        (SchemeMap R1.baseMap) (SchemeMap R2.baseMap) eS)
      (eC : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap) ≫ A.base.map ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap) ≫ A.base.map)
      (heC : eC = (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        (SchemeMap A.chartMap) A.base.map) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        A.chartComm ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        A.source.map f).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map) f ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        A.source.map f) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        A.chartComm.symm ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        (SchemeMap A.chartMap) A.base.map).symm)
      (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
        (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
      (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
        TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map ≫ SchemeMap A.chartMap)
      (hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
        TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map ≫ SchemeMap A.chartMap)
      (hC : cA ◁ (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map).hom =
        (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
          A.base.map).inv ≫
          hcA1.hom ▷ A.base.map ≫ eC.hom ≫ hcA2.inv ▷ A.base.map ≫
          (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
            A.base.map).hom)
      , (R1 = (Q.comp P1).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
        e hLeft) ∧ (R2 = (Q.comp P2).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
        e hLeft) ∧ (eX = R1.sourceComm.trans R2.sourceComm.symm) ∧ (eS = R1.baseComm.trans R2.baseComm.symm) ∧ (ℓX = TauCeti.Stack.twoFiberProduct.lift A.source.map A.source.map
        (SchemeMap R1.sourceMap) (SchemeMap R2.sourceMap) eX) ∧ (ℓS = TauCeti.Stack.twoFiberProduct.lift A.base.map A.base.map
        (SchemeMap R1.baseMap) (SchemeMap R2.baseMap) eS) ∧ (eC = (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        (SchemeMap A.chartMap) A.base.map) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        A.chartComm ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        A.source.map f).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map) f ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        A.source.map f) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        A.chartComm.symm ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        (SchemeMap A.chartMap) A.base.map).symm) ∧ (cA ◁ (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map).hom =
        (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
          A.base.map).inv ≫
          hcA1.hom ▷ A.base.map ≫ eC.hom ≫ hcA2.inv ▷ A.base.map ≫
          (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
            A.base.map).hom) := by
  obtain ⟨B, ⟨_P0⟩, Q, hQFlat, hQEtale⟩ :=
    relativeDmCotangentCommonRefinement A A' g h e
  have hLeft :
      Bicategory.whiskerRightIso
          (Bicategory.leftUnitor (a := X'.toSchPseudofunctor)
            (b := X.toSchPseudofunctor) g) f ≪≫ e =
        ((Bicategory.associator (a := X'.toSchPseudofunctor)
              (b := X'.toSchPseudofunctor) (c := X.toSchPseudofunctor)
              (d := S.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) g f) ≪≫
            (Bicategory.whiskerLeftIso (a := X'.toSchPseudofunctor)
              (b := X'.toSchPseudofunctor) (c := S.toSchPseudofunctor)
              (𝟙 X'.toSchPseudofunctor) e) ≪≫
            (Bicategory.associator (a := X'.toSchPseudofunctor)
              (b := X'.toSchPseudofunctor) (c := S'.toSchPseudofunctor)
              (d := S.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor) f' h).symm ≪≫
            (Bicategory.whiskerRightIso (a := X'.toSchPseudofunctor)
              (b := S'.toSchPseudofunctor) (c := S.toSchPseudofunctor)
              ((Bicategory.leftUnitor (a := X'.toSchPseudofunctor)
                  (b := S'.toSchPseudofunctor) f').trans
                (Bicategory.rightUnitor (a := X'.toSchPseudofunctor)
                  (b := S'.toSchPseudofunctor) f').symm) h) ≪≫
            (Bicategory.associator (a := X'.toSchPseudofunctor)
              (b := S'.toSchPseudofunctor) (c := S'.toSchPseudofunctor)
              (d := S.toSchPseudofunctor) f' (𝟙 S'.toSchPseudofunctor) h)) ≪≫
          Bicategory.whiskerLeftIso f'
            (Bicategory.leftUnitor (a := S'.toSchPseudofunctor)
              (b := S.toSchPseudofunctor) h) := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight]
    bicategory
  let R1 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e :=
    (Q.comp P1).transport
      (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
      (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
      e hLeft
  let R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e :=
    (Q.comp P2).transport
      (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
      (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
      e hLeft
  have hR1 : R1 = (Q.comp P1).transport
      (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
      (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
      e hLeft := rfl
  have hR2 : R2 = (Q.comp P2).transport
      (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
      (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
      e hLeft := rfl
  let eX : SchemeMap R1.sourceMap ≫ A.source.map ≅ SchemeMap R2.sourceMap ≫ A.source.map :=
    R1.sourceComm.trans R2.sourceComm.symm
  let eS : SchemeMap R1.baseMap ≫ A.base.map ≅ SchemeMap R2.baseMap ≫ A.base.map :=
    R1.baseComm.trans R2.baseComm.symm
  let ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift A.source.map A.source.map
      (SchemeMap R1.sourceMap) (SchemeMap R2.sourceMap) eX
  let ℓS : (schemeStack B.base.U).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift A.base.map A.base.map
      (SchemeMap R1.baseMap) (SchemeMap R2.baseMap) eS
  let eC : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap) ≫ A.base.map ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap) ≫ A.base.map :=
    (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        (SchemeMap A.chartMap) A.base.map) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        A.chartComm ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        A.source.map f).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map) f ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        A.source.map f) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        A.chartComm.symm ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        (SchemeMap A.chartMap) A.base.map).symm
  let cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift A.base.map A.base.map
      (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map ≫ SchemeMap A.chartMap)
      (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map ≫ SchemeMap A.chartMap) eC
  let hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map ≫ SchemeMap A.chartMap :=
    TauCeti.Stack.twoFiberProduct.liftCompFst A.base.map A.base.map _ _ eC
  let hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map ≫ SchemeMap A.chartMap :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd A.base.map A.base.map _ _ eC
  have heX : eX = R1.sourceComm.trans R2.sourceComm.symm := rfl
  have heS : eS = R1.baseComm.trans R2.baseComm.symm := rfl
  have hℓXdef : ℓX = TauCeti.Stack.twoFiberProduct.lift A.source.map A.source.map
      (SchemeMap R1.sourceMap) (SchemeMap R2.sourceMap) eX := rfl
  have hℓSdef : ℓS = TauCeti.Stack.twoFiberProduct.lift A.base.map A.base.map
      (SchemeMap R1.baseMap) (SchemeMap R2.baseMap) eS := rfl
  have heC : eC = (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        (SchemeMap A.chartMap) A.base.map) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        A.chartComm ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        A.source.map f).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map) f ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        A.source.map f) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        A.chartComm.symm ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        (SchemeMap A.chartMap) A.base.map).symm := rfl
  have hC : cA ◁ (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map).hom =
      (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
        A.base.map).inv ≫
        hcA1.hom ▷ A.base.map ≫ eC.hom ≫ hcA2.inv ▷ A.base.map ≫
        (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
          A.base.map).hom :=
    TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom A.base.map A.base.map _ _ eC
  exact ⟨B, Q, hLeft, hQFlat, hQEtale, R1, R2, hR1, hR2, eX, heX, eS, heS, ℓX, hℓXdef, ℓS,
    hℓSdef, eC, heC, cA, hcA1, hcA2, hC, hR1, hR2, heX, heS, hℓXdef, hℓSdef, heC, hC⟩

/-- The chart-map compatibility for the fibre-product chart map. -/
private theorem equalizingRefinementCompatChart
    {X S : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor}
    {eC : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap) ≫ A.base.map ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap) ≫ A.base.map}
    {hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map ≫ SchemeMap A.chartMap}
    {hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map ≫ SchemeMap A.chartMap}
    (heC : eC =
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
          (SchemeMap A.chartMap) A.base.map) ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
          A.chartComm ≪≫
        (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
          A.source.map f).symm ≪≫
        Bicategory.whiskerRightIso
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map) f ≪≫
        (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
          A.source.map f) ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
          A.chartComm.symm ≪≫
        (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
          (SchemeMap A.chartMap) A.base.map).symm)
    (hC : cA ◁ (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map).hom =
      (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
        A.base.map).inv ≫
        hcA1.hom ▷ A.base.map ≫ eC.hom ≫ hcA2.inv ▷ A.base.map ≫
        (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
          A.base.map).hom) :
    (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
          A.base.map).hom ≫
          (Bicategory.whiskerLeftIso cA
            (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
            (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
              A.base.map).inv =
          (Bicategory.whiskerRightIso hcA1 A.base.map).hom ≫
            (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
              (SchemeMap A.chartMap) A.base.map).hom ≫
              (Bicategory.whiskerLeftIso
                (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.chartComm).hom ≫
                (Bicategory.associator
                  (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.source.map f).inv ≫
                  (Bicategory.whiskerRightIso
                    (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map) f).hom ≫
                    (Bicategory.associator
                      (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) A.source.map
                      f).hom ≫
                      (Bicategory.whiskerLeftIso
                        (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                        A.chartComm).inv ≫
                        (Bicategory.associator
                          (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                          (SchemeMap A.chartMap) A.base.map).inv ≫
                          (Bicategory.whiskerRightIso hcA2 A.base.map).inv := by
  have h := congr_lift_chart hC
  rw [heC] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    Iso.trans_hom] at h
  repeat erw [← Category.assoc] at h
  repeat erw [← Category.assoc]
  exact h

/-- Compatibility data for the two lifts to the fibre products of the atlases. -/
private theorem equalizingRefinementCompat
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
        {B : RelativeDmCotangentPresentation f'}
    {R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e}
    {eX : SchemeMap R1.sourceMap ≫ A.source.map ≅ SchemeMap R2.sourceMap ≫ A.source.map}
    {eS : SchemeMap R1.baseMap ≫ A.base.map ≅ SchemeMap R2.baseMap ≫ A.base.map}
    {ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
        (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor}
    {ℓS : (schemeStack B.base.U).toSchPseudofunctor ⟶
        (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor}
    {eC : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap) ≫ A.base.map ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map ≫
        SchemeMap A.chartMap) ≫ A.base.map}
    {cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
        (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor}
    {hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
        TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map ≫ SchemeMap A.chartMap}
    {hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
        TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map ≫ SchemeMap A.chartMap}
    (heX : eX = R1.sourceComm.trans R2.sourceComm.symm)
    (heS : eS = R1.baseComm.trans R2.baseComm.symm)
    (hℓXdef : ℓX = TauCeti.Stack.twoFiberProduct.lift A.source.map A.source.map
      (SchemeMap R1.sourceMap) (SchemeMap R2.sourceMap) eX)
    (hℓSdef : ℓS = TauCeti.Stack.twoFiberProduct.lift A.base.map A.base.map
      (SchemeMap R1.baseMap) (SchemeMap R2.baseMap) eS)
    (heC : eC = (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        (SchemeMap A.chartMap) A.base.map) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        A.chartComm ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
        A.source.map f).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} A.source.map A.source.map) f ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        A.source.map f) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        A.chartComm.symm ≪≫
      (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map)
        (SchemeMap A.chartMap) A.base.map).symm)
    (hC : cA ◁ (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map).hom =
      (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
        A.base.map).inv ≫
        hcA1.hom ▷ A.base.map ≫ eC.hom ≫ hcA2.inv ▷ A.base.map ≫
        (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
          A.base.map).hom) :
    ∃       (hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
        SchemeMap R1.sourceMap)
      (hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
        SchemeMap R2.sourceMap)
      (hℓS1 : ℓS ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map =
        SchemeMap R1.baseMap)
      (hℓS2 : ℓS ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map =
        SchemeMap R2.baseMap)
      (hAugX :
        (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
          A.source.map).hom ≫
          (Bicategory.whiskerLeftIso ℓX
            (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)).hom ≫
            (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
              A.source.map).inv =
          (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
            R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv)
      (hAugS :
        (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
          A.base.map).hom ≫
          (Bicategory.whiskerLeftIso ℓS
            (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
            (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
              A.base.map).inv =
          (eqToIso (congrArg (· ≫ A.base.map) hℓS1)).hom ≫ R1.baseComm.hom ≫
            R2.baseComm.inv ≫ (eqToIso (congrArg (· ≫ A.base.map) hℓS2)).inv),
      ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
          SchemeMap R1.sourceMap ∧
        ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
          SchemeMap R2.sourceMap ∧
        ℓS ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map =
          SchemeMap R1.baseMap ∧
        ℓS ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map =
          SchemeMap R2.baseMap := by
  have hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
      SchemeMap R1.sourceMap := by
    rw [hℓXdef]
    exact lift_fst_eq A.source.map A.source.map (SchemeMap R1.sourceMap) (SchemeMap R2.sourceMap) eX
  have hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
      SchemeMap R2.sourceMap := by
    rw [hℓXdef]
    exact lift_snd_eq A.source.map A.source.map (SchemeMap R1.sourceMap) (SchemeMap R2.sourceMap) eX
  have hℓS1 : ℓS ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map =
      SchemeMap R1.baseMap := by
    rw [hℓSdef]
    exact lift_fst_eq A.base.map A.base.map (SchemeMap R1.baseMap) (SchemeMap R2.baseMap) eS
  have hℓS2 : ℓS ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map =
      SchemeMap R2.baseMap := by
    rw [hℓSdef]
    exact lift_snd_eq A.base.map A.base.map (SchemeMap R1.baseMap) (SchemeMap R2.baseMap) eS
  have hAugX :
        (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
          A.source.map).hom ≫
          (Bicategory.whiskerLeftIso ℓX
            (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)).hom ≫
            (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
              A.source.map).inv =
          (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
            R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv := by
    have hℓX1' : TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} A.source.map A.source.map
        (SchemeMap R1.sourceMap) (SchemeMap R2.sourceMap) eX ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map =
        SchemeMap R1.sourceMap := by
      rw [← hℓXdef]; exact hℓX1
    have hℓX2' : TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} A.source.map A.source.map
        (SchemeMap R1.sourceMap) (SchemeMap R2.sourceMap) eX ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.source.map A.source.map =
        SchemeMap R2.sourceMap := by
      rw [← hℓXdef]; exact hℓX2
    convert lift_aug A.source.map A.source.map (SchemeMap R1.sourceMap) (SchemeMap R2.sourceMap)
      R1.sourceComm R2.sourceComm eX heX hℓX1' hℓX2' using 1
    · subst hℓXdef
      rfl
    · subst hℓXdef
      exact HEq.rfl
    · subst hℓXdef
      exact HEq.rfl
  have hAugS :
        (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
          A.base.map).hom ≫
          (Bicategory.whiskerLeftIso ℓS
            (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
            (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
              A.base.map).inv =
          (eqToIso (congrArg (· ≫ A.base.map) hℓS1)).hom ≫ R1.baseComm.hom ≫
            R2.baseComm.inv ≫ (eqToIso (congrArg (· ≫ A.base.map) hℓS2)).inv := by
    have hℓS1' : TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} A.base.map A.base.map
        (SchemeMap R1.baseMap) (SchemeMap R2.baseMap) eS ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map =
        SchemeMap R1.baseMap := by
      rw [← hℓSdef]; exact hℓS1
    have hℓS2' : TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} A.base.map A.base.map
        (SchemeMap R1.baseMap) (SchemeMap R2.baseMap) eS ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.base.map A.base.map =
        SchemeMap R2.baseMap := by
      rw [← hℓSdef]; exact hℓS2
    convert lift_aug A.base.map A.base.map (SchemeMap R1.baseMap) (SchemeMap R2.baseMap)
      R1.baseComm R2.baseComm eS heS hℓS1' hℓS2' using 1
    · subst hℓSdef
      rfl
    · subst hℓSdef
      exact HEq.rfl
    · subst hℓSdef
      exact HEq.rfl
  exact ⟨hℓX1, hℓX2, hℓS1, hℓS2, hAugX, hAugS, hℓX1, hℓX2, hℓS1, hℓS2⟩

/-- The source augmentation pasting for the two lifts, before applying the
augmentation equality. -/
private theorem equalizingRefinementKeyX1
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation f'}
    {ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor} :
    (ℓX ◁ (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.source.map f).inv ≫ ℓX ◁ ((TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map).hom ▷ f) ≫ ℓX ◁ (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) A.source.map f).hom) =
        (((Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) (A.source.map ≫ f)).inv ≫ (Bicategory.associator (ℓX ≫ (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)) A.source.map f).inv) ≫ ((Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.source.map).hom ▷ f ≫ (ℓX ◁ (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map).hom) ▷ f ≫ (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) A.source.map).inv ▷ f) ≫ ((Bicategory.associator (ℓX ≫ (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)) A.source.map f).hom ≫ (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) (A.source.map ≫ f)).hom)) := by
  have key : ∀ {a b c d e : SchPseudofunctor.{u}} (ℓ : a ⟶ b) {p q : b ⟶ c}
      (s : c ⟶ d) (f : d ⟶ e) (η : p ≫ s ≅ q ≫ s),
      (ℓ ◁ (Bicategory.associator p s f).inv ≫ ℓ ◁ (η.hom ▷ f) ≫
        ℓ ◁ (Bicategory.associator q s f).hom) =
      (((Bicategory.associator ℓ p (s ≫ f)).inv ≫
        (Bicategory.associator (ℓ ≫ p) s f).inv) ≫
        ((Bicategory.associator ℓ p s).hom ▷ f ≫ (ℓ ◁ η.hom) ▷ f ≫
          (Bicategory.associator ℓ q s).inv ▷ f) ≫
        ((Bicategory.associator (ℓ ≫ q) s f).hom ≫
          (Bicategory.associator ℓ q (s ≫ f)).hom)) := by
    intro a b c d e ℓ p q s f η
    rw [Bicategory.whisker_assoc ℓ η.hom f]
    simp only [Category.assoc]
    rw [Bicategory.pentagon_inv_inv_hom_inv_inv_assoc ℓ p s f,
      Bicategory.pentagon_inv_inv_hom_hom_inv_assoc ℓ q s f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
      Category.id_comp, Bicategory.whiskerLeft_comp]
  exact key ℓX A.source.map f (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)

/-- The augmentation equality whiskered by the square morphism, with the
comparison cells rewritten via the whisker-right isomorphisms. -/
private theorem equalizingRefinementKeyX2a
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    {R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e}
    {ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor}
    {hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
      SchemeMap R1.sourceMap}
    {hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
      SchemeMap R2.sourceMap}
    (hAugX :
      (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
        A.source.map).hom ≫
        (Bicategory.whiskerLeftIso ℓX
          (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)).hom ≫
          (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
            A.source.map).inv =
        (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
          R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv) :
    (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.source.map).hom ▷ f ≫ (ℓX ◁ (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map).hom) ▷ f ≫ (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) A.source.map).inv ▷ f =
          (Bicategory.whiskerRightIso (eqToIso hℓX1) A.source.map).hom ▷ f ≫ R1.sourceComm.hom ▷ f ≫ R2.sourceComm.inv ▷ f ≫ (Bicategory.whiskerRightIso (eqToIso hℓX2) A.source.map).inv ▷ f := by
  have key : ∀ {a b c d e : SchPseudofunctor.{u}} (ℓ : a ⟶ b) {p q : b ⟶ c}
      (s : c ⟶ d) (f : d ⟶ e) (η : p ≫ s ≅ q ≫ s) {r1 r2 : a ⟶ c} {u : a ⟶ d}
      (t1 : r1 ≫ s ≅ u) (t2 : r2 ≫ s ≅ u) {hp : ℓ ≫ p = r1} {hq : ℓ ≫ q = r2}
      (hAug : (Bicategory.associator ℓ p s).hom ≫ (Bicategory.whiskerLeftIso ℓ η).hom ≫
          (Bicategory.associator ℓ q s).inv =
        (eqToIso (congrArg (· ≫ s) hp)).hom ≫ t1.hom ≫ t2.inv ≫
          (eqToIso (congrArg (· ≫ s) hq)).inv),
      (Bicategory.associator ℓ p s).hom ▷ f ≫ (ℓ ◁ η.hom) ▷ f ≫
          (Bicategory.associator ℓ q s).inv ▷ f =
        (Bicategory.whiskerRightIso (eqToIso hp) s).hom ▷ f ≫ t1.hom ▷ f ≫ t2.inv ▷ f ≫
          (Bicategory.whiskerRightIso (eqToIso hq) s).inv ▷ f := by
    intro a b c d e ℓ p q s f η r1 r2 u t1 t2 hp hq hAug
    have h := congrArg (· ▷ f) hAug
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeftIso_hom, eqToIso.hom,
      eqToIso.inv, Bicategory.eqToHom_whiskerRight] at h
    simp only [Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, eqToIso.hom,
      eqToIso.inv, Bicategory.eqToHom_whiskerRight]
    exact h
  exact key ℓX A.source.map f (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)
    R1.sourceComm R2.sourceComm hAugX

/-- Applying the augmentation equality to the source pasting. -/
private theorem equalizingRefinementKeyX2
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    {R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e}
    {ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor}
    {hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
      SchemeMap R1.sourceMap}
    {hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
      SchemeMap R2.sourceMap}
    (hAugX :
      (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
        A.source.map).hom ≫
        (Bicategory.whiskerLeftIso ℓX
          (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)).hom ≫
          (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
            A.source.map).inv =
        (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
          R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv) :
    (((Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) (A.source.map ≫ f)).inv ≫ (Bicategory.associator (ℓX ≫ (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)) A.source.map f).inv) ≫ ((Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.source.map).hom ▷ f ≫ (ℓX ◁ (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map).hom) ▷ f ≫ (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) A.source.map).inv ▷ f) ≫ ((Bicategory.associator (ℓX ≫ (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)) A.source.map f).hom ≫ (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) (A.source.map ≫ f)).hom)) =
(Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) (A.source.map ≫ f)).inv ≫ (Bicategory.associator (ℓX ≫ (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)) A.source.map f).inv ≫ (Bicategory.whiskerRightIso (eqToIso hℓX1) A.source.map).hom ▷ f ≫ R1.sourceComm.hom ▷ f ≫ R2.sourceComm.inv ▷ f ≫ (Bicategory.whiskerRightIso (eqToIso hℓX2) A.source.map).inv ▷ f ≫ (Bicategory.associator (ℓX ≫ (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)) A.source.map f).hom ≫ (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) (A.source.map ≫ f)).hom := by
  rw [equalizingRefinementKeyX2a (hℓX1 := hℓX1) (hℓX2 := hℓX2) hAugX]
  repeat erw [Category.assoc]

/-- The source augmentation pasting for the two lifts, conjugated to the
fibre-product source lift. -/
private theorem equalizingRefinementKeyX
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    {R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e}
    {ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor}
    {hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
      SchemeMap R1.sourceMap}
    {hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
      SchemeMap R2.sourceMap}
    (hAugX :
      (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
        A.source.map).hom ≫
        (Bicategory.whiskerLeftIso ℓX
          (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)).hom ≫
          (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
            A.source.map).inv =
        (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
          R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv) :
    (ℓX ◁ (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.source.map f).inv ≫ ℓX ◁ ((TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map).hom ▷ f) ≫ ℓX ◁ (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) A.source.map f).hom) =
        (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) (A.source.map ≫ f)).inv ≫ (Bicategory.associator (ℓX ≫ (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)) A.source.map f).inv ≫ (Bicategory.whiskerRightIso (eqToIso hℓX1) A.source.map).hom ▷ f ≫ R1.sourceComm.hom ▷ f ≫ R2.sourceComm.inv ▷ f ≫ (Bicategory.whiskerRightIso (eqToIso hℓX2) A.source.map).inv ▷ f ≫ (Bicategory.associator (ℓX ≫ (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)) A.source.map f).hom ≫ (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) (A.source.map ≫ f)).hom := by
  exact (equalizingRefinementKeyX1).trans (equalizingRefinementKeyX2 (hℓX1 := hℓX1) (hℓX2 := hℓX2) hAugX)

/-- The final chart pasting step: the distributed pasting of the source lift
followed by the fibre-product chart map equals the chart identifications
composed with the middle pasting. -/
private theorem equalizingRefinementChartPsiFinal
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    {R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e}
    {ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor}
    {cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor}
    {hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map ≫ SchemeMap A.chartMap}
    {hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map ≫ SchemeMap A.chartMap}
    (hcAcompat :
      (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
        A.base.map).hom ≫
        (Bicategory.whiskerLeftIso cA
          (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
          (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
            A.base.map).inv =
        (Bicategory.whiskerRightIso hcA1 A.base.map).hom ≫
          (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
            (SchemeMap A.chartMap) A.base.map).hom ≫
            (Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.chartComm).hom ≫
              (Bicategory.associator
                (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.source.map f).inv ≫
                (Bicategory.whiskerRightIso
                  (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map) f).hom ≫
                  (Bicategory.associator
                    (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) A.source.map
                    f).hom ≫
                    (Bicategory.whiskerLeftIso
                      (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                      A.chartComm).inv ≫
                      (Bicategory.associator
                        (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                        (SchemeMap A.chartMap) A.base.map).inv ≫
                        (Bicategory.whiskerRightIso hcA2 A.base.map).inv)    {hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
      SchemeMap R1.sourceMap}
    {hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
      SchemeMap R2.sourceMap}
    (hAugX :
      (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
        A.source.map).hom ≫
        (Bicategory.whiskerLeftIso ℓX
          (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)).hom ≫
          (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
            A.source.map).inv =
        (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
          R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv)    {R1i : (ℓX ≫ cA) ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
      SchemeMap R1.sourceMap ≫ SchemeMap A.chartMap}
    {N1 : (ℓX ≫ cA) ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
      SchemeMap R2.sourceMap ≫ SchemeMap A.chartMap}
    {MID : (SchemeMap R1.sourceMap ≫ SchemeMap A.chartMap) ≫ A.base.map ⟶
      (SchemeMap R2.sourceMap ≫ SchemeMap A.chartMap) ≫ A.base.map}
    (hR1i : R1i =
        Bicategory.associator ℓX cA
        (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map) ≪≫
      Bicategory.whiskerLeftIso ℓX hcA1 ≪≫
      (Bicategory.associator ℓX
        (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
        (SchemeMap A.chartMap)).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hℓX1) (SchemeMap A.chartMap))
    (hN1 : N1 =
        Bicategory.associator ℓX cA
        (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map) ≪≫
      Bicategory.whiskerLeftIso ℓX hcA2 ≪≫
      (Bicategory.associator ℓX
        (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
        (SchemeMap A.chartMap)).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hℓX2) (SchemeMap A.chartMap))
    (hMID : MID =
        (Bicategory.associator (SchemeMap R1.sourceMap) (SchemeMap A.chartMap) A.base.map).hom ≫
      (SchemeMap R1.sourceMap ◁ A.chartComm.hom) ≫
      (Bicategory.associator (SchemeMap R1.sourceMap) A.source.map f).inv ≫
      R1.sourceComm.hom ▷ f ≫ R2.sourceComm.inv ▷ f ≫
      (Bicategory.associator (SchemeMap R2.sourceMap) A.source.map f).hom ≫
      (SchemeMap R2.sourceMap ◁ A.chartComm.inv) ≫
      (Bicategory.associator (SchemeMap R2.sourceMap) (SchemeMap A.chartMap) A.base.map).inv) :
    (Bicategory.associator ℓX cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)).hom ▷ A.base.map ≫ (Bicategory.associator ℓX (cA ≫ (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)) A.base.map).hom ≫ (ℓX ◁ (hcA1.hom ▷ A.base.map) ≫ ℓX ◁ (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) (SchemeMap A.chartMap) A.base.map).hom ≫ ℓX ◁ ((TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) ◁ A.chartComm.hom) ≫ ((Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) (A.source.map ≫ f)).inv ≫ (Bicategory.associator (ℓX ≫ (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)) A.source.map f).inv ≫ (Bicategory.whiskerRightIso (eqToIso hℓX1) A.source.map).hom ▷ f ≫ R1.sourceComm.hom ▷ f ≫ R2.sourceComm.inv ▷ f ≫ (Bicategory.whiskerRightIso (eqToIso hℓX2) A.source.map).inv ▷ f ≫ (Bicategory.associator (ℓX ≫ (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)) A.source.map f).hom ≫ (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) (A.source.map ≫ f)).hom) ≫ ℓX ◁ ((TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) ◁ A.chartComm.inv) ≫ ℓX ◁ (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) (SchemeMap A.chartMap) A.base.map).inv ≫ ℓX ◁ (hcA2.inv ▷ A.base.map)) ≫ (Bicategory.associator ℓX (cA ≫ (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)) A.base.map).inv ≫ (Bicategory.associator ℓX cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)).inv ▷ A.base.map =
      R1i.hom ▷ A.base.map ≫ MID ≫ N1.inv ▷ A.base.map := by
  have key : ∀ {a b b2 cs cb x sob : SchPseudofunctor.{u}} (ℓ : a ⟶ b) (cA : b ⟶ b2)
      {p1 q1 : b ⟶ cs} {p2 q2 : b2 ⟶ cb} (sSrc : cs ⟶ x) (sBase : cb ⟶ sob)
      (chart : cs ⟶ cb) (f : x ⟶ sob)
      (hc1 : cA ≫ p2 ≅ p1 ≫ chart) (hc2 : cA ≫ q2 ≅ q1 ≫ chart)
      (chartComm : chart ≫ sBase ≅ sSrc ≫ f)
      {r1 r2 : a ⟶ cs} {u0 : a ⟶ x} (sc1 : r1 ≫ sSrc ≅ u0) (sc2 : r2 ≫ sSrc ≅ u0)
      {hp1 : ℓ ≫ p1 = r1} {hp2 : ℓ ≫ q1 = r2}
      {R1i : (ℓ ≫ cA) ≫ p2 ≅ r1 ≫ chart} {N1 : (ℓ ≫ cA) ≫ q2 ≅ r2 ≫ chart}
      {MID : (r1 ≫ chart) ≫ sBase ⟶ (r2 ≫ chart) ≫ sBase}
      (hR1i : R1i = Bicategory.associator ℓ cA p2 ≪≫ Bicategory.whiskerLeftIso ℓ hc1 ≪≫
        (Bicategory.associator ℓ p1 chart).symm ≪≫
        Bicategory.whiskerRightIso (eqToIso hp1) chart)
      (hN1 : N1 = Bicategory.associator ℓ cA q2 ≪≫ Bicategory.whiskerLeftIso ℓ hc2 ≪≫
        (Bicategory.associator ℓ q1 chart).symm ≪≫
        Bicategory.whiskerRightIso (eqToIso hp2) chart)
      (hMID : MID = (Bicategory.associator r1 chart sBase).hom ≫ (r1 ◁ chartComm.hom) ≫
        (Bicategory.associator r1 sSrc f).inv ≫ sc1.hom ▷ f ≫ sc2.inv ▷ f ≫
        (Bicategory.associator r2 sSrc f).hom ≫ (r2 ◁ chartComm.inv) ≫
        (Bicategory.associator r2 chart sBase).inv),
      (Bicategory.associator ℓ cA p2).hom ▷ sBase ≫
        (Bicategory.associator ℓ (cA ≫ p2) sBase).hom ≫
        (ℓ ◁ (hc1.hom ▷ sBase) ≫ ℓ ◁ (Bicategory.associator p1 chart sBase).hom ≫
          ℓ ◁ (p1 ◁ chartComm.hom) ≫
          ((Bicategory.associator ℓ p1 (sSrc ≫ f)).inv ≫
            (Bicategory.associator (ℓ ≫ p1) sSrc f).inv ≫
            (Bicategory.whiskerRightIso (eqToIso hp1) sSrc).hom ▷ f ≫ sc1.hom ▷ f ≫
            sc2.inv ▷ f ≫ (Bicategory.whiskerRightIso (eqToIso hp2) sSrc).inv ▷ f ≫
            (Bicategory.associator (ℓ ≫ q1) sSrc f).hom ≫
            (Bicategory.associator ℓ q1 (sSrc ≫ f)).hom) ≫
          ℓ ◁ (q1 ◁ chartComm.inv) ≫
          ℓ ◁ (Bicategory.associator q1 chart sBase).inv ≫ ℓ ◁ (hc2.inv ▷ sBase)) ≫
        (Bicategory.associator ℓ (cA ≫ q2) sBase).inv ≫
        (Bicategory.associator ℓ cA q2).inv ▷ sBase =
      R1i.hom ▷ sBase ≫ MID ≫ N1.inv ▷ sBase := by
    intro a b b2 cs cb x sob ℓ cA p1 q1 p2 q2 sSrc sBase chart f hc1 hc2 chartComm r1 r2 u0
      sc1 sc2 hp1 hp2 R1i N1 MID hR1i hN1 hMID
    subst hp1
    subst hp2
    rw [hR1i, hN1, hMID]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Bicategory.comp_whiskerLeft]
    simp
  exact key ℓX cA A.source.map A.base.map (SchemeMap A.chartMap) f hcA1 hcA2 A.chartComm
    R1.sourceComm R2.sourceComm hR1i hN1 hMID

/-- The source-side chart pasting equation for the generic compatibility lemma. -/
private theorem equalizingRefinementChartPsi
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    {R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e}
    {ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor}
    {cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor}
    {hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map ≫ SchemeMap A.chartMap}
    {hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map ≫ SchemeMap A.chartMap}
    (hcAcompat :
      (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
        A.base.map).hom ≫
        (Bicategory.whiskerLeftIso cA
          (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
          (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
            A.base.map).inv =
        (Bicategory.whiskerRightIso hcA1 A.base.map).hom ≫
          (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
            (SchemeMap A.chartMap) A.base.map).hom ≫
            (Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.chartComm).hom ≫
              (Bicategory.associator
                (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.source.map f).inv ≫
                (Bicategory.whiskerRightIso
                  (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map) f).hom ≫
                  (Bicategory.associator
                    (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) A.source.map
                    f).hom ≫
                    (Bicategory.whiskerLeftIso
                      (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                      A.chartComm).inv ≫
                      (Bicategory.associator
                        (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                        (SchemeMap A.chartMap) A.base.map).inv ≫
                        (Bicategory.whiskerRightIso hcA2 A.base.map).inv)    {hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
      SchemeMap R1.sourceMap}
    {hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
      SchemeMap R2.sourceMap}
    (hAugX :
      (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
        A.source.map).hom ≫
        (Bicategory.whiskerLeftIso ℓX
          (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)).hom ≫
          (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
            A.source.map).inv =
        (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
          R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv)    {R1i : (ℓX ≫ cA) ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
      SchemeMap R1.sourceMap ≫ SchemeMap A.chartMap}
    {N1 : (ℓX ≫ cA) ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
      SchemeMap R2.sourceMap ≫ SchemeMap A.chartMap}
    {MID : (SchemeMap R1.sourceMap ≫ SchemeMap A.chartMap) ≫ A.base.map ⟶
      (SchemeMap R2.sourceMap ≫ SchemeMap A.chartMap) ≫ A.base.map}
    (hR1i : R1i =
        Bicategory.associator ℓX cA
        (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map) ≪≫
      Bicategory.whiskerLeftIso ℓX hcA1 ≪≫
      (Bicategory.associator ℓX
        (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
        (SchemeMap A.chartMap)).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hℓX1) (SchemeMap A.chartMap))
    (hN1 : N1 =
        Bicategory.associator ℓX cA
        (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map) ≪≫
      Bicategory.whiskerLeftIso ℓX hcA2 ≪≫
      (Bicategory.associator ℓX
        (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
        (SchemeMap A.chartMap)).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hℓX2) (SchemeMap A.chartMap))
    (hMID : MID =
        (Bicategory.associator (SchemeMap R1.sourceMap) (SchemeMap A.chartMap) A.base.map).hom ≫
      (SchemeMap R1.sourceMap ◁ A.chartComm.hom) ≫
      (Bicategory.associator (SchemeMap R1.sourceMap) A.source.map f).inv ≫
      R1.sourceComm.hom ▷ f ≫ R2.sourceComm.inv ▷ f ≫
      (Bicategory.associator (SchemeMap R2.sourceMap) A.source.map f).hom ≫
      (SchemeMap R2.sourceMap ◁ A.chartComm.inv) ≫
      (Bicategory.associator (SchemeMap R2.sourceMap) (SchemeMap A.chartMap) A.base.map).inv) :
    (Bicategory.associator (ℓX ≫ cA) (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map) A.base.map).hom ≫ (ℓX ≫ cA) ◁ (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map).hom ≫ (Bicategory.associator (ℓX ≫ cA) (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map) A.base.map).inv =
      R1i.hom ▷ A.base.map ≫ MID ≫ N1.inv ▷ A.base.map := by
  have key : ∀ {a b b2 cs cb x sob : SchPseudofunctor.{u}} (ℓ : a ⟶ b) (cA : b ⟶ b2)
      {p1 q1 : b ⟶ cs} {p2 q2 : b2 ⟶ cb} (sSrc : cs ⟶ x) (sBase : cb ⟶ sob)
      (chart : cs ⟶ cb) (f : x ⟶ sob)
      (ηSrc : p1 ≫ sSrc ≅ q1 ≫ sSrc) (ηBase : p2 ≫ sBase ≅ q2 ≫ sBase)
      (hc1 : cA ≫ p2 ≅ p1 ≫ chart) (hc2 : cA ≫ q2 ≅ q1 ≫ chart)
      (chartComm : chart ≫ sBase ≅ sSrc ≫ f)
      {r1 r2 : a ⟶ cs} {u0 : a ⟶ x} (sc1 : r1 ≫ sSrc ≅ u0) (sc2 : r2 ≫ sSrc ≅ u0)
      {hp1 : ℓ ≫ p1 = r1} {hp2 : ℓ ≫ q1 = r2}
      (hcAcompat : (Bicategory.associator cA p2 sBase).hom ≫
          (Bicategory.whiskerLeftIso cA ηBase).hom ≫
          (Bicategory.associator cA q2 sBase).inv =
        (Bicategory.whiskerRightIso hc1 sBase).hom ≫
          (Bicategory.associator p1 chart sBase).hom ≫
          (Bicategory.whiskerLeftIso p1 chartComm).hom ≫
          (Bicategory.associator p1 sSrc f).inv ≫
          (Bicategory.whiskerRightIso ηSrc f).hom ≫
          (Bicategory.associator q1 sSrc f).hom ≫
          (Bicategory.whiskerLeftIso q1 chartComm).inv ≫
          (Bicategory.associator q1 chart sBase).inv ≫
          (Bicategory.whiskerRightIso hc2 sBase).inv)
      (hKey : (ℓ ◁ (Bicategory.associator p1 sSrc f).inv ≫ ℓ ◁ (ηSrc.hom ▷ f) ≫
          ℓ ◁ (Bicategory.associator q1 sSrc f).hom) =
        ((Bicategory.associator ℓ p1 (sSrc ≫ f)).inv ≫
          (Bicategory.associator (ℓ ≫ p1) sSrc f).inv ≫
          (Bicategory.whiskerRightIso (eqToIso hp1) sSrc).hom ▷ f ≫ sc1.hom ▷ f ≫
          sc2.inv ▷ f ≫ (Bicategory.whiskerRightIso (eqToIso hp2) sSrc).inv ▷ f ≫
          (Bicategory.associator (ℓ ≫ q1) sSrc f).hom ≫
          (Bicategory.associator ℓ q1 (sSrc ≫ f)).hom)),
      (Bicategory.associator (ℓ ≫ cA) p2 sBase).hom ≫ (ℓ ≫ cA) ◁ ηBase.hom ≫
        (Bicategory.associator (ℓ ≫ cA) q2 sBase).inv =
      (Bicategory.associator ℓ cA p2).hom ▷ sBase ≫
        (Bicategory.associator ℓ (cA ≫ p2) sBase).hom ≫
        (ℓ ◁ (hc1.hom ▷ sBase) ≫ ℓ ◁ (Bicategory.associator p1 chart sBase).hom ≫
          ℓ ◁ (p1 ◁ chartComm.hom) ≫
          ((Bicategory.associator ℓ p1 (sSrc ≫ f)).inv ≫
            (Bicategory.associator (ℓ ≫ p1) sSrc f).inv ≫
            (Bicategory.whiskerRightIso (eqToIso hp1) sSrc).hom ▷ f ≫ sc1.hom ▷ f ≫
            sc2.inv ▷ f ≫ (Bicategory.whiskerRightIso (eqToIso hp2) sSrc).inv ▷ f ≫
            (Bicategory.associator (ℓ ≫ q1) sSrc f).hom ≫
            (Bicategory.associator ℓ q1 (sSrc ≫ f)).hom) ≫
          ℓ ◁ (q1 ◁ chartComm.inv) ≫
          ℓ ◁ (Bicategory.associator q1 chart sBase).inv ≫ ℓ ◁ (hc2.inv ▷ sBase)) ≫
        (Bicategory.associator ℓ (cA ≫ q2) sBase).inv ≫
        (Bicategory.associator ℓ cA q2).inv ▷ sBase := by
    intro a b b2 cs cb x sob ℓ cA p1 q1 p2 q2 sSrc sBase chart f ηSrc ηBase hc1 hc2
      chartComm r1 r2 u0 sc1 sc2 hp1 hp2 hcAcompat hKey
    subst hp1
    subst hp2
    have hfront : (Bicategory.associator (ℓ ≫ cA) p2 sBase).hom ≫
        (Bicategory.associator ℓ cA (p2 ≫ sBase)).hom ≫ ℓ ◁ (cA ◁ ηBase.hom) ≫
        (Bicategory.associator ℓ cA (q2 ≫ sBase)).inv ≫
        (Bicategory.associator (ℓ ≫ cA) q2 sBase).inv =
      (Bicategory.associator ℓ cA p2).hom ▷ sBase ≫
        (Bicategory.associator ℓ (cA ≫ p2) sBase).hom ≫
        ℓ ◁ (Bicategory.associator cA p2 sBase).hom ≫ ℓ ◁ (cA ◁ ηBase.hom) ≫
        (Bicategory.associator ℓ cA (q2 ≫ sBase)).inv ≫
        (Bicategory.associator (ℓ ≫ cA) q2 sBase).inv := by
      rw [← Bicategory.pentagon_hom_hom_inv_hom_hom_assoc ℓ cA p2 sBase]
      simp only [← Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
        Bicategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
    have hback : (Bicategory.associator ℓ cA p2).hom ▷ sBase ≫
        (Bicategory.associator ℓ (cA ≫ p2) sBase).hom ≫
        ℓ ◁ (Bicategory.associator cA p2 sBase).hom ≫ ℓ ◁ (cA ◁ ηBase.hom) ≫
        (Bicategory.associator ℓ cA (q2 ≫ sBase)).inv ≫
        (Bicategory.associator (ℓ ≫ cA) q2 sBase).inv =
      (Bicategory.associator ℓ cA p2).hom ▷ sBase ≫
        (Bicategory.associator ℓ (cA ≫ p2) sBase).hom ≫
        ℓ ◁ (Bicategory.associator cA p2 sBase).hom ≫ ℓ ◁ (cA ◁ ηBase.hom) ≫
        ℓ ◁ (Bicategory.associator cA q2 sBase).inv ≫
        (Bicategory.associator ℓ (cA ≫ q2) sBase).inv ≫
        (Bicategory.associator ℓ cA q2).inv ▷ sBase := by
      rw [← Bicategory.pentagon_inv_inv_hom_inv_inv_assoc ℓ cA q2 sBase]
      simp only [← Category.assoc, ← Bicategory.comp_whiskerRight, Iso.hom_inv_id,
        Bicategory.id_whiskerRight, Category.comp_id, Category.id_comp]
    have hcomp := congrArg (ℓ ◁ ·) hcAcompat
    simp at hcomp
    have hcomp' := congrArg (· ≫ ((Bicategory.associator ℓ (cA ≫ q2) sBase).inv ≫
      (Bicategory.associator ℓ cA q2).inv ▷ sBase)) hcomp
    simp only [Category.assoc] at hcomp'
    have hKey' := congrArg (· ≫ (ℓ ◁ (q1 ◁ chartComm.inv) ≫
      ℓ ◁ (Bicategory.associator q1 chart sBase).inv ≫ ℓ ◁ (hc2.inv ▷ sBase) ≫
      (Bicategory.associator ℓ (cA ≫ q2) sBase).inv ≫
      (Bicategory.associator ℓ cA q2).inv ▷ sBase)) hKey
    simp only [Category.assoc] at hKey'
    rw [Bicategory.comp_whiskerLeft]
    simp only [Category.assoc]
    rw [hfront, hback, hcomp', hKey']
  exact (key ℓX cA A.source.map A.base.map (SchemeMap A.chartMap) f
    (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)
    (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map) hcA1 hcA2 A.chartComm
    R1.sourceComm R2.sourceComm hcAcompat
    (equalizingRefinementKeyX (hℓX1 := hℓX1) (hℓX2 := hℓX2) hAugX)).trans
    (equalizingRefinementChartPsiFinal (hℓX1 := hℓX1) (hℓX2 := hℓX2) hcAcompat hAugX
      hR1i hN1 hMID)

/-- The chart comparison for the fibre-product chart map, via the generic
two-fibre-product compatibility lemma applied to the two chart identifications. -/
private theorem equalizingRefinementChart
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    {R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e}
    {ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor}
    {ℓS : (schemeStack B.base.U).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor}
    {cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor}
    {hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map ≫ SchemeMap A.chartMap}
    {hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map ≫ SchemeMap A.chartMap}
    (hcAcompat :
      (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
        A.base.map).hom ≫
        (Bicategory.whiskerLeftIso cA
          (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
          (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
            A.base.map).inv =
        (Bicategory.whiskerRightIso hcA1 A.base.map).hom ≫
          (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
            (SchemeMap A.chartMap) A.base.map).hom ≫
            (Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.chartComm).hom ≫
              (Bicategory.associator
                (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.source.map f).inv ≫
                (Bicategory.whiskerRightIso
                  (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map) f).hom ≫
                  (Bicategory.associator
                    (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) A.source.map
                    f).hom ≫
                    (Bicategory.whiskerLeftIso
                      (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                      A.chartComm).inv ≫
                      (Bicategory.associator
                        (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                        (SchemeMap A.chartMap) A.base.map).inv ≫
                        (Bicategory.whiskerRightIso hcA2 A.base.map).inv)
    {hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
      SchemeMap R1.sourceMap}
    {hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
      SchemeMap R2.sourceMap}
    {hℓS1 : ℓS ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map =
      SchemeMap R1.baseMap}
    {hℓS2 : ℓS ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map =
      SchemeMap R2.baseMap}
    (hAugX :
      (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
        A.source.map).hom ≫
        (Bicategory.whiskerLeftIso ℓX
          (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)).hom ≫
          (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
            A.source.map).inv =
        (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
          R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv)
    (hAugS :
      (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
        A.base.map).hom ≫
        (Bicategory.whiskerLeftIso ℓS
          (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
          (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
            A.base.map).inv =
        (eqToIso (congrArg (· ≫ A.base.map) hℓS1)).hom ≫ R1.baseComm.hom ≫
          R2.baseComm.inv ≫ (eqToIso (congrArg (· ≫ A.base.map) hℓS2)).inv) :
    Nonempty (SchemeMap B.chartMap ≫ ℓS ≅ ℓX ≫ cA) := by
  let d1 : SchemeMap B.chartMap ≫ SchemeMap R1.baseMap ≅
      SchemeMap R1.sourceMap ≫ SchemeMap A.chartMap :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map B.chartMap)
        (yoneda.map R1.baseMap)).symm ≪≫
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (show yoneda.map B.chartMap ≫ yoneda.map R1.baseMap =
          yoneda.map R1.sourceMap ≫ yoneda.map A.chartMap by
          simp only [← Functor.map_comp, R1.chartsComm])) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map R1.sourceMap)
        (yoneda.map A.chartMap)
  let d2 : SchemeMap B.chartMap ≫ SchemeMap R2.baseMap ≅
      SchemeMap R2.sourceMap ≫ SchemeMap A.chartMap :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map B.chartMap)
        (yoneda.map R2.baseMap)).symm ≪≫
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (show yoneda.map B.chartMap ≫ yoneda.map R2.baseMap =
          yoneda.map R2.sourceMap ≫ yoneda.map A.chartMap by
          simp only [← Functor.map_comp, R2.chartsComm])) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map R2.sourceMap)
        (yoneda.map A.chartMap)
  let L1 : (SchemeMap B.chartMap ≫ ℓS) ≫
      TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
      SchemeMap R1.sourceMap ≫ SchemeMap A.chartMap :=
    Bicategory.associator (SchemeMap B.chartMap) ℓS
        (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map) ≪≫
      Bicategory.whiskerLeftIso (SchemeMap B.chartMap) (eqToIso hℓS1) ≪≫ d1
  let R1i : (ℓX ≫ cA) ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
      SchemeMap R1.sourceMap ≫ SchemeMap A.chartMap :=
    Bicategory.associator ℓX cA
        (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map) ≪≫
      Bicategory.whiskerLeftIso ℓX hcA1 ≪≫
      (Bicategory.associator ℓX
        (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
        (SchemeMap A.chartMap)).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hℓX1) (SchemeMap A.chartMap)
  let M1 : (SchemeMap B.chartMap ≫ ℓS) ≫
      TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
      SchemeMap R2.sourceMap ≫ SchemeMap A.chartMap :=
    Bicategory.associator (SchemeMap B.chartMap) ℓS
        (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map) ≪≫
      Bicategory.whiskerLeftIso (SchemeMap B.chartMap) (eqToIso hℓS2) ≪≫ d2
  let N1 : (ℓX ≫ cA) ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
      SchemeMap R2.sourceMap ≫ SchemeMap A.chartMap :=
    Bicategory.associator ℓX cA
        (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map) ≪≫
      Bicategory.whiskerLeftIso ℓX hcA2 ≪≫
      (Bicategory.associator ℓX
        (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
        (SchemeMap A.chartMap)).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hℓX2) (SchemeMap A.chartMap)
  let MID : (SchemeMap R1.sourceMap ≫ SchemeMap A.chartMap) ≫ A.base.map ⟶
      (SchemeMap R2.sourceMap ≫ SchemeMap A.chartMap) ≫ A.base.map :=
    (Bicategory.associator (SchemeMap R1.sourceMap) (SchemeMap A.chartMap) A.base.map).hom ≫
      (SchemeMap R1.sourceMap ◁ A.chartComm.hom) ≫
      (Bicategory.associator (SchemeMap R1.sourceMap) A.source.map f).inv ≫
      R1.sourceComm.hom ▷ f ≫ R2.sourceComm.inv ▷ f ≫
      (Bicategory.associator (SchemeMap R2.sourceMap) A.source.map f).hom ≫
      (SchemeMap R2.sourceMap ◁ A.chartComm.inv) ≫
      (Bicategory.associator (SchemeMap R2.sourceMap) (SchemeMap A.chartMap) A.base.map).inv
  have hφ : (Bicategory.associator (SchemeMap B.chartMap ≫ ℓS)
        (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map) A.base.map).hom ≫
      (SchemeMap B.chartMap ≫ ℓS) ◁
        (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map).hom ≫
        (Bicategory.associator (SchemeMap B.chartMap ≫ ℓS)
          (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map) A.base.map).inv =
      (L1.hom ▷ A.base.map) ≫ MID ≫ (M1.inv ▷ A.base.map) := by
    have pasting :
        ∀ {𝓑 : Type (u + 2)} [Bicategory 𝓑]
        {U U' V V' X X' S S' P : 𝓑}
        {p : U ⟶ V} {q : U' ⟶ V'}
        {src : U ⟶ X} {src' : U' ⟶ X'} {tgt : V ⟶ S} {tgt' : V' ⟶ S'}
        {f : X ⟶ S} {f' : X' ⟶ S'} {g : X' ⟶ X} {h : S' ⟶ S}
        {e : g ≫ f ≅ f' ≫ h}
        (chart : p ≫ tgt ≅ src ≫ f) (chart' : q ≫ tgt' ≅ src' ≫ f')
        {k₁ k₂ : U' ⟶ U} {l₁ l₂ : V' ⟶ V} {ℓ : V' ⟶ P} {π₁ π₂ : P ⟶ V}
        (sc₁ : k₁ ≫ src ≅ src' ≫ g) (sc₂ : k₂ ≫ src ≅ src' ≫ g)
        (bc₁ : l₁ ≫ tgt ≅ tgt' ≫ h) (bc₂ : l₂ ≫ tgt ≅ tgt' ≫ h)
        (d₁ : q ≫ l₁ ≅ k₁ ≫ p) (d₂ : q ≫ l₂ ≅ k₂ ≫ p)
        (η : π₁ ≫ tgt ≅ π₂ ≫ tgt) {hp₁ : ℓ ≫ π₁ = l₁} {hp₂ : ℓ ≫ π₂ = l₂},
        let acrossStack := ((α_ src' g f).trans (whiskerLeftIso src' e)).trans
          (α_ src' f' h).symm
        let acrossPrime := whiskerRightIso chart'.symm h
        let acrossBase (l : V' ⟶ V) (bc : l ≫ tgt ≅ tgt' ≫ h) :=
          ((α_ q tgt' h).trans (whiskerLeftIso q bc).symm).trans (α_ q l tgt).symm
        let direct (k : U' ⟶ U) :=
          ((α_ k src f).trans (whiskerLeftIso k chart).symm).trans (α_ k p tgt).symm
        ((((whiskerRightIso sc₁ f).trans acrossStack).trans acrossPrime).trans
            (acrossBase l₁ bc₁)).trans (whiskerRightIso d₁ tgt) = direct k₁ →
        ((((whiskerRightIso sc₂ f).trans acrossStack).trans acrossPrime).trans
            (acrossBase l₂ bc₂)).trans (whiskerRightIso d₂ tgt) = direct k₂ →
        (α_ ℓ π₁ tgt).hom ≫ ℓ ◁ η.hom ≫ (α_ ℓ π₂ tgt).inv =
          (eqToIso (congrArg (· ≫ tgt) hp₁)).hom ≫ bc₁.hom ≫
            bc₂.inv ≫ (eqToIso (congrArg (· ≫ tgt) hp₂)).inv →
        let L := α_ q ℓ π₁ ≪≫ whiskerLeftIso q (eqToIso hp₁) ≪≫ d₁
        let M := α_ q ℓ π₂ ≪≫ whiskerLeftIso q (eqToIso hp₂) ≪≫ d₂
        (α_ (q ≫ ℓ) π₁ tgt).hom ≫ (q ≫ ℓ) ◁ η.hom ≫ (α_ (q ≫ ℓ) π₂ tgt).inv =
          (L.hom ▷ tgt) ≫ ((α_ k₁ p tgt).hom ≫ k₁ ◁ chart.hom ≫
            (α_ k₁ src f).inv ≫ sc₁.hom ▷ f ≫ sc₂.inv ▷ f ≫ (α_ k₂ src f).hom ≫
            k₂ ◁ chart.inv ≫ (α_ k₂ p tgt).inv) ≫ (M.inv ▷ tgt) := by
      intro 𝓑 _ U U' V V' X X' S S' P p q src src' tgt tgt' f f' g h e chart chart'
        k₁ k₂ l₁ l₂ ℓ π₁ π₂ sc₁ sc₂ bc₁ bc₂ d₁ d₂ η hp₁ hp₂
        acrossStack acrossPrime acrossBase direct coh₁ coh₂ aug L M
      have leg (k : U' ⟶ U) (l : V' ⟶ V)
          (sc : k ≫ src ≅ src' ≫ g) (bc : l ≫ tgt ≅ tgt' ≫ h) (d : q ≫ l ≅ k ≫ p)
          (coh : ((((whiskerRightIso sc f).trans acrossStack).trans acrossPrime).trans
              (acrossBase l bc)).trans (whiskerRightIso d tgt) = direct k) :
          whiskerRightIso d tgt ≪≫ (direct k).symm ≪≫ whiskerRightIso sc f =
            (α_ q l tgt) ≪≫ whiskerLeftIso q bc ≪≫ (α_ q tgt' h).symm ≪≫
              acrossPrime.symm ≪≫ acrossStack.symm := by
        rw [← coh]
        apply Iso.ext
        simp only [acrossBase, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
          Category.comp_id]
      subst l₁
      subst l₂
      have front := congrArg Iso.hom (leg k₁ (ℓ ≫ π₁) sc₁ bc₁ d₁ coh₁)
      have back := congrArg Iso.inv (leg k₂ (ℓ ≫ π₂) sc₂ bc₂ d₂ coh₂)
      simp only [direct, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
        Category.assoc] at front back
      have aug' := congrArg (q ◁ ·) aug
      simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id,
        whiskerLeft_comp] at aug'
      have first :
          (α_ (q ≫ ℓ) π₁ tgt).hom ≫ (α_ q ℓ (π₁ ≫ tgt)).hom =
            (α_ q ℓ π₁).hom ▷ tgt ≫ (α_ q (ℓ ≫ π₁) tgt).hom ≫
              q ◁ (α_ ℓ π₁ tgt).hom :=
        (Bicategory.pentagon q ℓ π₁ tgt).symm
      have last :
          q ◁ (α_ ℓ π₂ tgt).inv ≫ (α_ q (ℓ ≫ π₂) tgt).inv ≫
            (α_ q ℓ π₂).inv ▷ tgt =
            (α_ q ℓ (π₂ ≫ tgt)).inv ≫ (α_ (q ≫ ℓ) π₂ tgt).inv :=
        Bicategory.pentagon_inv q ℓ π₂ tgt
      rw [Bicategory.comp_whiskerLeft]
      simp only [Category.assoc, reassoc_of% first, ← last]
      rw [reassoc_of% aug']
      simp only [L, M, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
        eqToIso_refl, Iso.refl_hom, Iso.refl_inv, whiskerLeft_id, Category.comp_id,
        Category.id_comp, comp_whiskerRight, Category.assoc]
      rw [reassoc_of% front, reassoc_of% back]
      simp only [Iso.inv_hom_id_assoc]
    exact pasting (𝓑 := SchPseudofunctor.{u})
      (p := SchemeMap A.chartMap) (q := SchemeMap B.chartMap)
      (src := A.source.map) (src' := B.source.map) (tgt := A.base.map) (tgt' := B.base.map)
      (f := f) (f' := f') (g := g) (h := h) (e := e) (ℓ := ℓS)
      A.chartComm B.chartComm
      R1.sourceComm R2.sourceComm R1.baseComm R2.baseComm d1 d2
      (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)
      (hp₁ := hℓS1) (hp₂ := hℓS2) R1.coherent R2.coherent hAugS
  have hψ : (Bicategory.associator (ℓX ≫ cA) (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map) A.base.map).hom ≫
      (ℓX ≫ cA) ◁ (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map).hom ≫
        (Bicategory.associator (ℓX ≫ cA) (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map) A.base.map).inv =
      (R1i.hom ▷ A.base.map) ≫ MID ≫ (N1.inv ▷ A.base.map) :=
    equalizingRefinementChartPsi (hℓX1 := hℓX1) (hℓX2 := hℓX2) hcAcompat hAugX rfl rfl rfl
  obtain ⟨iso, -⟩ := coherentFibreCompatibleIso A.base.map A.base.map
    (SchemeMap B.chartMap ≫ ℓS) (ℓX ≫ cA) _ _ L1 R1i M1 N1 MID hφ hψ
  exact ⟨iso⟩

/-- Two lifts of the same square agree over the source and target stacks after a common
refinement of the primed presentation: the composites with the refinement lift, as a pair,
to the fibre product of the source atlas with itself over the source stack, and likewise
for the target atlases over the target stack, together with the chart map of the fibre products,
the chart 2-cell, and the augmentation equalities. This is the compatible augmented
homotopy datum for the two lifts; it is constructed from the canonical lifts and the
chart commutations of the lifts, not from arbitrary lifts with the same projections. -/
@[blueprint "relative_dm_cotangent_equalizing_refinement"]
theorem equalizing_refinement_exists
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    (P1 P2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A A' g h e) :
    ∃ (B : RelativeDmCotangentPresentation f')
      (Q : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X') (S' := S')
        A' B (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
        ((Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').trans
          (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').symm))
      (hLeft : _)
      (hQFlat : AlgebraicGeometry.Flat Q.baseMap)
      (hQEtale : AlgebraicGeometry.Etale
        (CategoryTheory.Limits.pullback.lift Q.sourceMap B.chartMap Q.chartsComm))
      (R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
        A B g h e)
      (hR1 : R1 = (Q.comp P1).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
        e hLeft)
      (hR2 : R2 = (Q.comp P2).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
        e hLeft)
      (ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
        (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor)
      (ℓS : (schemeStack B.base.U).toSchPseudofunctor ⟶
        (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
      (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
        (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
      (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
        TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map ≫ SchemeMap A.chartMap)
      (hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
        TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map ≫ SchemeMap A.chartMap)
      (hcAcompat :
        (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
          A.base.map).hom ≫
          (Bicategory.whiskerLeftIso cA
            (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
            (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
              A.base.map).inv =
          (Bicategory.whiskerRightIso hcA1 A.base.map).hom ≫
            (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
              (SchemeMap A.chartMap) A.base.map).hom ≫
              (Bicategory.whiskerLeftIso
                (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.chartComm).hom ≫
                (Bicategory.associator
                  (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.source.map f).inv ≫
                  (Bicategory.whiskerRightIso
                    (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map) f).hom ≫
                    (Bicategory.associator
                      (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) A.source.map
                      f).hom ≫
                      (Bicategory.whiskerLeftIso
                        (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                        A.chartComm).inv ≫
                        (Bicategory.associator
                          (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                          (SchemeMap A.chartMap) A.base.map).inv ≫
                          (Bicategory.whiskerRightIso hcA2 A.base.map).inv)
      (hchart : SchemeMap B.chartMap ≫ ℓS ≅ ℓX ≫ cA)
      (hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
        SchemeMap R1.sourceMap)
      (hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
        SchemeMap R2.sourceMap)
      (hℓS1 : ℓS ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map =
        SchemeMap R1.baseMap)
      (hℓS2 : ℓS ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map =
        SchemeMap R2.baseMap)
      (hAugX :
        (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
          A.source.map).hom ≫
          (Bicategory.whiskerLeftIso ℓX
            (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)).hom ≫
            (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
              A.source.map).inv =
          (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
            R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv)
      (hAugS :
        (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
          A.base.map).hom ≫
          (Bicategory.whiskerLeftIso ℓS
            (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
            (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
              A.base.map).inv =
          (eqToIso (congrArg (· ≫ A.base.map) hℓS1)).hom ≫ R1.baseComm.hom ≫
            R2.baseComm.inv ≫ (eqToIso (congrArg (· ≫ A.base.map) hℓS2)).inv),
      ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
          SchemeMap R1.sourceMap ∧
        ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
          SchemeMap R2.sourceMap ∧
        ℓS ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map =
          SchemeMap R1.baseMap ∧
        ℓS ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map =
          SchemeMap R2.baseMap := by
  obtain ⟨B, Q, hLeft, hQFlat, hQEtale, R1, R2, hR1, hR2, eX, heX, eS, heS, ℓX, hℓXdef, ℓS,
    hℓSdef, eC, heC, cA, hcA1, hcA2, hC, -⟩ :=
    equalizingRefinementData1 P1 P2
  have hcAcompat := equalizingRefinementCompatChart heC hC
  obtain ⟨hℓX1, hℓX2, hℓS1, hℓS2, hAugX, hAugS, -⟩ :=
    equalizingRefinementCompat (A' := A') heX heS hℓXdef hℓSdef heC hC
  obtain ⟨hchart⟩ := equalizingRefinementChart (hℓX1 := hℓX1) (hℓX2 := hℓX2) (hℓS1 := hℓS1)
      (hℓS2 := hℓS2) hcAcompat hAugX hAugS
  exact ⟨B, Q, hLeft, hQFlat, hQEtale, R1, R2, hR1, hR2, ℓX, ℓS, cA, hcA1, hcA2,
    hcAcompat, hchart, hℓX1, hℓX2, hℓS1, hℓS2, hAugX, hAugS,
    hℓX1, hℓX2, hℓS1, hℓS2⟩

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
