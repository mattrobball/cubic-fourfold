module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.cone_test
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u
attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram
  pointedQuotientEvaluationRestriction
/-- The chart comparison of a classified diagram on a cover, with its projection to test schemes. -/
theorem mixedUnitSectionTestAbstract {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {P Z : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (z : P.CoGrothendieck ⥤ Z.CoGrothendieck) (W : Z.CoGrothendieck ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let B := (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H
    ∀ (χ : B ⋙ Over.forget S ≅ Pseudofunctor.CoGrothendieck.forget P)
      (_ : ∀ x, ∃ h, χ.hom.app x = eqToHom h)
      (t : H.CoGrothendieck) (u : ∀ x : P.CoGrothendieck, x.base ⟶ ((torsorTotalSpace G).obj t).X.left)
      (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
      (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
        Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G),
    (let Y := Φ
    let T := actionSectionFunctor A X.property.1
    let σ := trivialTorsorPointedFamily G
    ∃ (s : ∀ x, (Y.obj x).base.base ⟶ ((torsorTotalSpace G).obj (Y.obj x).base).X)
      (i : ∀ x, (Y.obj x).fiber.val.obj (unitLabel (s x)) ≅ T.obj (op x)),
      (∀ x, ∃ h, (i x).hom.base = eqToHom h) ∧
      (∀ x, (eqToHom (Functor.congr_obj hΦ x).symm).base ≫ s x = σ.sec x.base ≫ ((torsorTotalSpace G).map
        (eqToHom (Functor.congr_obj hΦ x).symm)).hom) ∧
      ∀ {x y : X.val.CoGrothendieck} (f : x ⟶ y),
        ∃ h : (Y.map f).base.base ≫ s y = s x ≫ ((torsorTotalSpace G).map (Y.map f).base).hom,
          (pointedQuotientEvaluationRestriction G A X.property.1 (Y.map f) (Y.map f).base.base
            (s x) (s y) h).val = (i y).hom ≫ T.map f.op ≫ (i x).inv) →
    ∀ (p : P ⟶ sliceExtension X.val)
      (ε : (trivialTorsorFunctor G).obj ((torsorTotalSpace G).obj t).X ⟶ t)
      (_ : (trivialTorsorPointedFamily G).sec ((torsorTotalSpace G).obj t).X ≫ ((torsorTotalSpace G).map ε).hom =
        (eqToHom (trivialTorsorFunctor_forget G)).app ((torsorTotalSpace G).obj t).X)
      (ρ : R ⟶ (Functor.const _).obj t)
      (s : B ⟶ (z ⋙ R) ⋙ E)
      (_ : s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _)
      (_ : ∀ x, (s.app x ≫ E.map (ρ.app (z.obj x))).left = χ.hom.app x ≫ u x),
    let T := map p ⋙ sliceExtensionTotalComparison X.val
    ∀ (α : T ⋙ Φ ≅ z ⋙ W)
      (_ : ∀ x, let ν := eqToHom (Functor.congr_obj hΦ (T.obj x)).symm ≫ (α.hom.app x).base
        ∃ g : (T.obj x).base ⟶ ((torsorTotalSpace G).obj t).X, (∃ h, g.left = eqToHom h ≫ u x) ∧
          ν ≫ ρ.app (z.obj x) = (trivialTorsorFunctor G).map g ≫ ε),
    let e := pointedQuotientEvaluationFunctor G A X.property.1 (z ⋙ W) s
    let D := coherentActionUnitLabelledDiagram A X.property.1 B e.val e.property.1
    let mark := Functor.isoWhiskerRight (eqToIso D.property) (Over.forget S) ≪≫ χ
    ∃ j : T ≅ D.val, ∀ x, (totalProj X.val).map (j.hom.app x) ≫ mark.hom.app x =
      (sliceExtensionTotalComparisonProjection X.val).hom.app ((map p).obj x) := by
  intro H R E B χ hχ t u Φ hΦ pres p ε hε ρ s hs hu T α hparam
  let π := Functor.isoWhiskerLeft (map p) (sliceExtensionTotalComparisonProjection X.val)
  have hπ : ∀ x, ∃ h, π.hom.app x = eqToHom h := fun x => ⟨((map p).obj x).fiber.2,rfl⟩
  exact mixedUnitParameterChart G X A T (z ⋙ W) Φ hΦ pres s π χ hπ hχ α t ε hε
    (fun x => ρ.app (z.obj x)) u (fun x => NatTrans.congr_app hs x) hu hparam

end HodgeAtoms
