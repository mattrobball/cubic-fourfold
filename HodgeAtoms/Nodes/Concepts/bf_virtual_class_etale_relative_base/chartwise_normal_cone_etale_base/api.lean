module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The chartwise normal-cone condition is equivalent to its unfolded existential form. -/
theorem chartwiseNormalCone_iff
    {S : Scheme.{0}}
    {B : StackOver S}
    {X : StackOver S}
    (hB : IsAlgebraicStack B.X)
    (atlas : SmoothAtlas B.X.toSchPseudofunctor)
    (p : StackInGroupoids.Hom X.X B.X)
    (Ecal : StackOver S)
    (coneData : PresentationCompatibleClosedSubconeStack X Ecal.X)
    (G₁ : StackOver S)
    (quotient : StackOver.Hom G₁ Ecal)
    (proj : StackOver.Hom G₁ X)
    (N : StackInGroupoids.{0})
    (projN : StackInGroupoids.Hom N X.X)
    (toAmbient : StackInGroupoids.Hom N Ecal.X)
    (toAmbientOver : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := N.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (toAmbient.vcomp coneData.p) projN) :
    ChartwiseNormalCone hB atlas p Ecal coneData G₁ quotient proj
        N projN toAmbient toAmbientOver ↔
      (
    let C := coneData.subcone.toStackOver Ecal
    let incl := ClosedSubstack.inclusionOver Ecal coneData.subcone
    let toC : C.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
      incl.left.vcomp coneData.p
    let C_G := StackOver.twoFibreProduct incl quotient
    let toCone : C_G.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst incl.left quotient.left
    let toPres : C_G.X.toSchPseudofunctor ⟶ G₁.X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd incl.left quotient.left
    let toG : C_G.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
      toPres.vcomp proj.left
    let triangle : G₁.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
      quotient.left.vcomp coneData.p
    let alongX : G₁.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := proj.left
    let isInduced
        {K F H Y : StackInGroupoids.{0}}
        {f : F.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
        {g : H.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
        (L : K.toSchPseudofunctor ⟶ (twoFibreProductStack f g).toSchPseudofunctor)
        (A : K.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
        (B : K.toSchPseudofunctor ⟶ H.toSchPseudofunctor)
        (η : A ≫ f ≅ B ≫ g) : Prop :=
      ∃ (eA : L ≫ TauCeti.Stack.twoFiberProduct.fst f g ≅ A)
        (eB : L ≫ TauCeti.Stack.twoFiberProduct.snd f g ≅ B),
        eA.hom ▷ f ≫ η.hom =
          (α_ L (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫
          L ◁ (twoFibreProductComm f g).hom ≫
          (α_ L (TauCeti.Stack.twoFiberProduct.snd f g) g).inv ≫
          eB.hom ▷ g
    ∃ θ : triangle ≅ alongX,
      let coneToG : toCone ≫ toC ≅ toG :=
        (α_ toCone incl.left coneData.p).symm ≪≫
        whiskerRightIso (twoFibreProductComm incl.left quotient.left) coneData.p ≪≫
        α_ toPres quotient.left coneData.p ≪≫
        whiskerLeftIso toPres θ
      ∀ (W : RelativeConeEmbeddingChart p),
        let Q := chosenRelativeConeChartQuotient hB atlas W
        let chartProjection :
            (schemeStack W.U).toSchPseudofunctor.CoGrothendieck ⥤ Over W.U :=
          { obj := fun x => Over.mk (pt (yoneda.obj W.U) x.fiber)
            map := fun f => Over.homMk f.base (hom_eq (yoneda.obj W.U) f.fiber).symm
            map_id := fun _ => Over.OverMorphism.ext rfl
            map_comp := fun _ _ => Over.OverMorphism.ext rfl }
        let localSubcone := twoFibreProductStack toC W.toSource
        let localAmbient := twoFibreProductStack coneData.p W.toSource
        let localNormal := twoFibreProductStack projN W.toSource
        let localPresentation := twoFibreProductStack proj.left W.toSource
        let localPullback := twoFibreProductStack toG W.toSource
        let ηNormal :
            (TauCeti.Stack.twoFiberProduct.fst projN W.toSource ≫ toAmbient) ≫ coneData.p ≅
              TauCeti.Stack.twoFiberProduct.snd projN W.toSource ≫ W.toSource :=
          α_ (TauCeti.Stack.twoFiberProduct.fst projN W.toSource) toAmbient coneData.p ≪≫
          whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst projN W.toSource) toAmbientOver ≪≫
          twoFibreProductComm projN W.toSource
        let ηSubcone :
            (TauCeti.Stack.twoFiberProduct.fst toC W.toSource ≫ incl.left) ≫ coneData.p ≅
              TauCeti.Stack.twoFiberProduct.snd toC W.toSource ≫ W.toSource :=
          α_ (TauCeti.Stack.twoFiberProduct.fst toC W.toSource) incl.left coneData.p ≪≫
          twoFibreProductComm toC W.toSource
        let ηPres :
            (TauCeti.Stack.twoFiberProduct.fst proj.left W.toSource ≫ quotient.left) ≫ coneData.p ≅
              TauCeti.Stack.twoFiberProduct.snd proj.left W.toSource ≫ W.toSource :=
          α_ (TauCeti.Stack.twoFiberProduct.fst proj.left W.toSource) quotient.left coneData.p ≪≫
          whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst proj.left W.toSource) θ ≪≫
          twoFibreProductComm proj.left W.toSource
        let ηPullToSubcone :
            (TauCeti.Stack.twoFiberProduct.fst toG W.toSource ≫ toCone) ≫ toC ≅
              TauCeti.Stack.twoFiberProduct.snd toG W.toSource ≫ W.toSource :=
          α_ (TauCeti.Stack.twoFiberProduct.fst toG W.toSource) toCone toC ≪≫
          whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst toG W.toSource) coneToG ≪≫
          twoFibreProductComm toG W.toSource
        let ηPullToPres :
            (TauCeti.Stack.twoFiberProduct.fst toG W.toSource ≫ toPres) ≫ proj.left ≅
              TauCeti.Stack.twoFiberProduct.snd toG W.toSource ≫ W.toSource :=
          α_ (TauCeti.Stack.twoFiberProduct.fst toG W.toSource) toPres proj.left ≪≫
          twoFibreProductComm toG W.toSource
        ∃
          (quotientStack : StackInGroupoids.{0})
          (quotientModel : Pseudofunctor.CoGrothendieck
            quotientStack.toSchPseudofunctor ≌ Pseudofunctor.CoGrothendieck Q)
          (quotientInNormal : quotientStack.toSchPseudofunctor ⟶
            localNormal.toSchPseudofunctor)
          (normalInAmbient : localNormal.toSchPseudofunctor ⟶
            localAmbient.toSchPseudofunctor)
          (cW : localSubcone.toSchPseudofunctor ⟶ localAmbient.toSchPseudofunctor)
          (gammaW : localPresentation.toSchPseudofunctor ⟶ localAmbient.toSchPseudofunctor)
          (toSubconeW : localPullback.toSchPseudofunctor ⟶ localSubcone.toSchPseudofunctor)
          (toPresW : localPullback.toSchPseudofunctor ⟶ localPresentation.toSchPseudofunctor)
          (subconeEquivalence : Pseudofunctor.CoGrothendieck localSubcone.toSchPseudofunctor ≌
            Pseudofunctor.CoGrothendieck Q)
          (pullEquivalence : Pseudofunctor.CoGrothendieck localPullback.toSchPseudofunctor ≌
            Limits.CategoricalPullback
              (quotientModel.inverse ⋙
                Pseudofunctor.CoGrothendieck.map
                  (quotientInNormal.vcomp normalInAmbient))
              (Pseudofunctor.CoGrothendieck.map gammaW)),
          let jW := quotientModel.inverse ⋙
            Pseudofunctor.CoGrothendieck.map quotientInNormal
          let qW := quotientModel.inverse ⋙
            Pseudofunctor.CoGrothendieck.map (quotientInNormal.vcomp normalInAmbient)
          IsClosedImmersion quotientInNormal ∧
          IsClosedImmersion (quotientInNormal.vcomp normalInAmbient) ∧
          Nonempty (jW ⋙ Pseudofunctor.CoGrothendieck.map
              (TauCeti.Stack.twoFiberProduct.snd projN W.toSource) ⋙
              chartProjection ≅ Pseudofunctor.CoGrothendieck.forget Q) ∧
          isInduced normalInAmbient
            (TauCeti.Stack.twoFiberProduct.fst projN W.toSource ≫ toAmbient)
            (TauCeti.Stack.twoFiberProduct.snd projN W.toSource) ηNormal ∧
          isInduced cW
            (TauCeti.Stack.twoFiberProduct.fst toC W.toSource ≫ incl.left)
            (TauCeti.Stack.twoFiberProduct.snd toC W.toSource) ηSubcone ∧
          isInduced gammaW
            (TauCeti.Stack.twoFiberProduct.fst proj.left W.toSource ≫ quotient.left)
            (TauCeti.Stack.twoFiberProduct.snd proj.left W.toSource) ηPres ∧
          isInduced toSubconeW
            (TauCeti.Stack.twoFiberProduct.fst toG W.toSource ≫ toCone)
            (TauCeti.Stack.twoFiberProduct.snd toG W.toSource) ηPullToSubcone ∧
          isInduced toPresW
            (TauCeti.Stack.twoFiberProduct.fst toG W.toSource ≫ toPres)
            (TauCeti.Stack.twoFiberProduct.snd toG W.toSource) ηPullToPres ∧
          Nonempty (qW ⋙ Pseudofunctor.CoGrothendieck.map
              (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource) ⋙
              chartProjection ≅ Pseudofunctor.CoGrothendieck.forget Q) ∧
          Nonempty (Pseudofunctor.CoGrothendieck.map cW ≅
            subconeEquivalence.functor ⋙ qW) ∧
          Nonempty (Pseudofunctor.CoGrothendieck.map
              (cW.vcomp (TauCeti.Stack.twoFiberProduct.fst coneData.p W.toSource)) ≅
            subconeEquivalence.functor ⋙ qW ⋙
              Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst coneData.p W.toSource)) ∧
          Nonempty (Pseudofunctor.CoGrothendieck.map
              (cW.vcomp (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource)) ≅
            subconeEquivalence.functor ⋙ qW ⋙
              Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource)) ∧
          Nonempty (pullEquivalence.functor ⋙
              Limits.CategoricalPullback.π₁ qW (Pseudofunctor.CoGrothendieck.map gammaW) ≅
            Pseudofunctor.CoGrothendieck.map toSubconeW ⋙ subconeEquivalence.functor) ∧
          Nonempty (pullEquivalence.functor ⋙
              Limits.CategoricalPullback.π₂ qW (Pseudofunctor.CoGrothendieck.map gammaW) ≅
            Pseudofunctor.CoGrothendieck.map toPresW)
      ) := by
  rfl

end HodgeAtoms.Stack
