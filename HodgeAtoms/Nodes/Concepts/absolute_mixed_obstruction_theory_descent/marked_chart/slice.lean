module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget
  sliceExtensionTotalComparison

/-- The marked chart of a good pair, with the map to the stack written on the extension of the
pseudofunctor to all schemes. -/
theorem goodPairMarkedChart_slice {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (X : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) X.val) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G X A
    let M := StackOver.ofSlice X.val X.property.1 X.property.2
    let I := sliceExtensionTotalComparison X.val
    let c := map (a.toQuotient q).left
    let z := map (a.principalProjection q).left
    let W : _ ⥤ StackActionQuotientTotal G A :=
      c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking G X A).val
    let U := a.pair.torsorObject.E
    let w : (a.principalCover q).X.toSchPseudofunctor ⟶ (schemeStack U.left).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (StackOver.twoFibreProductSnd q a.classifying).left
        (schemeStackMap a.pair.torsorObject.π.left)
    ∃ ρ : R ⟶ (Functor.const _).obj t,
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x)) ∧
      ∃ s : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E,
        s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _ ∧
        (∀ x, (s.app x ≫ E.map (ρ.app (z.obj x))).left = χ.hom.app x ≫ x.fiber.snd.down.as) ∧
        ∃ p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension X.val,
          IsTwoCartesian (A := (a.principalCover q).X) (B := M.X) (C := schemeStack U.left)
            (D := schemeStack S) p w M.toBase (schemeStackMap U.hom) ∧
          ∀ x,
            let w₁ := W.obj (z.obj x)
            ∃ e : (⟨w₁.base.base, coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w₁.base)
                w₁.base.base (s.app x) w₁.fiber⟩ : X.val.CoGrothendieck) ≅ I.obj ((map p).obj x),
              ∃ h, e.hom.base.left = eqToHom h := by
  intro S G P H q M I c z W R t E χ U w
  obtain ⟨ρ, hρ, s, hs, hu, p, e, hsq, hval⟩ := goodPairMarkedChart a X A
  refine ⟨ρ, hρ, s, hs, hu, p, ?_, hval⟩
  obtain ⟨sq, h₁, h₂, h₃, -⟩ := hsq.exists_square
  exact ⟨sq, h₁, h₂, h₃⟩

end HodgeAtoms.Stack
