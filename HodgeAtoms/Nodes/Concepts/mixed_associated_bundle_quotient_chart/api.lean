module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
import all HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart

/-! # Unfolding API for `MixedAssociatedBundleQuotientChart` -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Rep(" S "," Y ")" => (StackOver.mk (schemeStack (Over.left Y))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom Y))) : StackOver S)

/-- Eliminate `MixedAssociatedBundleQuotientChart` into its defining torsor map, section map,
and pointwise chart equations. -/
theorem MixedAssociatedBundleQuotientChart.unfold {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
    (X Y : Over (Spec (CommRingCat.of k)))
    (rep : F.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X))
    (cover : a.pair.torsorObject.E ⊗ X ⟶ Y)
    (yr : StackOver.Hom (a.mixed (stackActionQuotientForget _ F A)) Rep(Spec (CommRingCat.of k),Y))
    (h : MixedAssociatedBundleQuotientChart a F A X Y rep cover yr) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G F A
    let c := map (a.toQuotient q).left
    let z := map (a.principalProjection q).left
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking G F A).val
    ∃ (ρ : R ⟶ (Functor.const _).obj t)
      (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x)) ∧
      sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _ ∧
      ∀ x,
        let w := W.obj (z.obj x)
        let U := w.base.base
        let u := sectionMap.app x ≫ E.map (ρ.app (z.obj x))
        let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base) U (sectionMap.app x) w.fiber
        let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) => K.obj ⟨op U⟩) rep
        let f : U ⟶ X := ((eqToHom h).toFunctor.obj y).down.as
        u.left = χ.hom.app x ≫ x.fiber.snd.down.as ∧
        (CartesianMonoidalCategory.lift u f ≫ cover).left =
          χ.hom.app x ≫ ((z ⋙ map yr.left).obj x).fiber.down.as := by
  exact h

/-- Introduce `MixedAssociatedBundleQuotientChart` from its defining torsor map, section map,
and pointwise chart equations. -/
theorem MixedAssociatedBundleQuotientChart.mk {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
    (X Y : Over (Spec (CommRingCat.of k)))
    (rep : F.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X))
    (cover : a.pair.torsorObject.E ⊗ X ⟶ Y)
    (yr : StackOver.Hom (a.mixed (stackActionQuotientForget _ F A)) Rep(Spec (CommRingCat.of k),Y))
    (h :
      let S := Spec (CommRingCat.of k)
      let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
      let P := stackActionQuotientSlicePresentation G F A
      let H := quotientSlice G.X (Over.mk (𝟙 S))
      let q := stackActionQuotientForget G F A
      let c := map (a.toQuotient q).left
      let z := map (a.principalProjection q).left
      let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
      let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
      let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
      let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
      let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking G F A).val
      ∃ (ρ : R ⟶ (Functor.const _).obj t)
        (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
        (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x)) ∧
        sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _ ∧
        ∀ x,
          let w := W.obj (z.obj x)
          let U := w.base.base
          let u := sectionMap.app x ≫ E.map (ρ.app (z.obj x))
          let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base) U (sectionMap.app x) w.fiber
          let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) => K.obj ⟨op U⟩) rep
          let f : U ⟶ X := ((eqToHom h).toFunctor.obj y).down.as
          u.left = χ.hom.app x ≫ x.fiber.snd.down.as ∧
          (CartesianMonoidalCategory.lift u f ≫ cover).left =
            χ.hom.app x ≫ ((z ⋙ map yr.left).obj x).fiber.down.as) :
    MixedAssociatedBundleQuotientChart a F A X Y rep cover yr :=
  h

end HodgeAtoms.Stack
