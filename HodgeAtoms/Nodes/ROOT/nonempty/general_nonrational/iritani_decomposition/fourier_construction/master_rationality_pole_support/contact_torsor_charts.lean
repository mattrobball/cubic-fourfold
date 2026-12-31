module

public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.scheme_action_equivariant_maps.api
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Pull back to the total space of the torsor. The diagonal gives a section. -/
theorem contact_torsor_cover {S : Scheme.{0}} (G : Grp (Over S))
    {Q : StackInGroupoids.{0}}
    (R : Q.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (χ : R ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor)
    (x : Q.toSchPseudofunctor.CoGrothendieck) :
    ∃ (y : Q.toSchPseudofunctor.CoGrothendieck) (k : y ⟶ x),
      Flat k.base ∧ LocallyOfFinitePresentation k.base ∧ Surjective k.base ∧
      ∃ s : (R.obj y).base ⟶ ((torsorTotalSpace G).obj (R.obj y)).X,
        s ≫ (torsorTotalProjection G).app (R.obj y) = 𝟙 _ := by
  let E := (torsorTotalSpace G).obj (R.obj x)
  let π : E.X ⟶ (R.obj x).base := (torsorTotalProjection G).app (R.obj x)
  have ht : IsFppfGTorsor (G := G.X) π := (R.obj x).fiber.isTorsor
  let f := π.left ≫ χ.hom.app x
  let y := Pseudofunctor.CoGrothendieck.domainCartesianLift x.fiber f
  let k : y ⟶ x := Pseudofunctor.CoGrothendieck.cartesianLift x.fiber f
  refine ⟨y, k, show Flat (π.left ≫ χ.hom.app x) from inferInstance,
    show LocallyOfFinitePresentation (π.left ≫ χ.hom.app x) from inferInstance,
    show Surjective (π.left ≫ χ.hom.app x) from inferInstance, ?_⟩
  have h : (R.map k).base.left = χ.hom.app y ≫ π.left := by
    have e := χ.hom.naturality k
    change (R.map k).base.left ≫ χ.hom.app x = χ.hom.app y ≫ π.left ≫ χ.hom.app x at e
    exact (cancel_mono (χ.hom.app x)).mp (e.trans (Category.assoc _ _ _).symm)
  let u : (R.obj y).base ⟶ E.X := Over.homMk (χ.hom.app y) (by
    rw [← Over.w π, ← Category.assoc, ← h, Over.w])
  have w : u ≫ π = 𝟙 _ ≫ (R.map k).base := by
    rw [Category.id_comp]
    exact Over.OverMorphism.ext h.symm
  have sq := torsorTotalSpaceCartesianSquare G (R.map k)
  exact ⟨sq.lift u (𝟙 _) w, sq.lift_snd _ _ _⟩

/-- Evaluation of the represented action is compatible with every arrow
in the total category, including changes of torsor and of test scheme. -/
theorem contact_torsor_evaluation {S : Scheme.{0}} (G : Grp (Over S))
    (X : Over S) [ModObj G.X X]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (rep : F = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X))
    (hA : A.action = (schemeActionPoints G X ⋙ discreteCat.{0, 1}).toPseudofunctor') :
    let X' : Mod (Over S) G.X := { X := X, mod := inferInstance }
    ∃ v : ∀ x : StackActionQuotientTotal G A, (torsorTotalSpace G).obj x.base ⟶ X',
      (∀ {x y : StackActionQuotientTotal G A} (k : x ⟶ y),
        (torsorTotalSpace G).map k.base ≫ v y = v x) ∧
      ∀ (x : StackActionQuotientTotal G A) (U : Over S)
          (s : U ⟶ ((torsorTotalSpace G).obj x.base).X),
        let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) => K.obj ⟨op U⟩) rep
        ((eqToHom h).toFunctor.obj (coherentEquivariantMap_at G A
          ((torsorTotalSpace G).obj x.base) U s x.fiber)).down.as = s ≫ (v x).hom := by
  obtain ⟨v, he, hm, hc⟩ := coherentEquivariantMap_at_scheme_eval_exists G X A rep hA
  refine ⟨fun x => v (Q := (torsorTotalSpace G).obj x.base) x.fiber, ?_, fun x U s => he U s _⟩
  intro x y k
  exact (hc ((torsorTotalSpace G).map k.base) y.fiber).symm.trans
    (hm (f₁ := x.fiber) (f₂ := (coherentEquivariantMapsPrecomp G A
      ((torsorTotalSpace G).map k.base)).obj y.fiber) k.fiber).symm

end HodgeAtoms.Stack
