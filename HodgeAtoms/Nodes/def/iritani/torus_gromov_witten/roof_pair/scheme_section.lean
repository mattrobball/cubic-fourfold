module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart.api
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

/-- A scheme chart supplies a labelled section on each test with a chosen principal coordinate. -/
theorem mixedSchemeChart_section {k : Type} [Field k] {r : ℕ} {v d : ℤ}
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
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let χ := Functor.isoWhiskerLeft c (actionQuotientUnderlyingTestMarking G F A).val
    ∃ (ρ : R ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x)) ∧
      ∀ (x : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck)
        (r : x.base ⟶ a.pair.torsorObject.E.left),
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) =
          r ≫ a.pair.torsorObject.π.left →
        let w := W.obj x
        let U := w.base.base
        ∃ s : U ⟶ w.base.fiber.E,
          let u := s ≫ E.map (ρ.app x)
          let y := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base) U s w.fiber
          let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) => K.obj ⟨op U⟩) rep
          let f : U ⟶ X := ((eqToHom h).toFunctor.obj y).down.as
          s ≫ w.base.fiber.π = 𝟙 _ ∧ u.left = χ.hom.app x ≫ r ∧
          (CartesianMonoidalCategory.lift u f ≫ cover).left =
            χ.hom.app x ≫ ((map yr.left).obj x).fiber.down.as := by
  intro S G P H q c W R t E χ
  obtain ⟨ρ, sectionMap, hρ, hs, hpt⟩ :=
    MixedAssociatedBundleQuotientChart.unfold a F A X Y rep cover yr h
  refine ⟨ρ, hρ, ?_⟩
  intro x r hr
  let xp : (a.principalCover q).X.toSchPseudofunctor.CoGrothendieck :=
    ⟨x.base, ⟨x.fiber, ⟨⟨r⟩⟩,
      eqToIso (by
        change ULift.up (Discrete.mk (x.fiber.snd.down.as)) =
          ULift.up (Discrete.mk (r ≫ a.pair.torsorObject.π.left))
        exact congrArg (fun g => ULift.up (Discrete.mk g)) hr)⟩⟩
  obtain ⟨hu, hcov⟩ := hpt xp
  refine ⟨sectionMap.app xp, ?_, ?_, ?_⟩
  · exact NatTrans.congr_app hs xp
  · exact hu
  · exact hcov

end HodgeAtoms.Stack
