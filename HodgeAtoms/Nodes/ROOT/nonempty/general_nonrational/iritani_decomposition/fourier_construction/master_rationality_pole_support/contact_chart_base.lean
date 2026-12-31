module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart

import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart.api
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)
/-- The map to the torsor base is determined by the orbit cover, on every mixed test. -/
theorem contact_chart_base {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))) F.val)
    (X : Over S) (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (rep : F.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X))
    (yr : StackOver.Hom (a.mixed (stackActionQuotientForget _ F A))
      (Rep ((Over.map a.pair.quotient.hom).obj Y)))
    (hcovY : cover.left ≫ Y.hom = (fst a.pair.torsorObject.E X).left ≫ a.pair.torsorObject.π.left)
    (hChart : MixedAssociatedBundleQuotientChart a F A X _ rep cover yr)
    (V : Scheme.{0}) (y₀ : (a.mixed (stackActionQuotientForget _ F A)).X.toSchPseudofunctor.obj ⟨op V⟩) :
    y₀.snd.down.as = ((yr.left.app ⟨op V⟩).toFunctor.obj y₀).down.as ≫ Y.hom := by
  let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
  let q := stackActionQuotientForget G F A
  let b := (StackOver.twoFibreProductSnd q a.classifying).left
  let U := a.pair.torsorObject.E
  let π := a.pair.torsorObject.π
  let _ := a.pair.torsorObject.act
  have _ : IsFppfGTorsor (G := G.X) π := a.pair.torsorObject.isTorsor
  let b₀ : V ⟶ a.pair.quotient.left := y₀.snd.down.as
  let W := pullback b₀ π.left
  let p := pullback.fst b₀ π.left
  let u := pullback.snd b₀ π.left
  let yW : (StackOver.twoFibreProduct q a.classifying).toOver.left.toSchPseudofunctor.obj ⟨op W⟩ :=
    ((StackOver.twoFibreProduct q a.classifying).toOver.left.toSchPseudofunctor.map
      p.op.toLoc).toFunctor.obj y₀
  have hcomm : ((b.app ⟨op W⟩).toFunctor.obj yW).down.as = u ≫ π.left := by
    have hnat := ((b.naturality p.op.toLoc).hom.toNatTrans.app y₀).eq
    change ((b.app ⟨op W⟩).toFunctor.obj yW).down.as = p ≫ b₀ at hnat
    exact hnat.trans pullback.condition
  let eobj : (StackOver.ofAlgSpace
      (Over.mk (Spaces.AlgSpace.ofScheme.map a.pair.torsorObject.E.hom))).X.toSchPseudofunctor.obj
      ⟨op W⟩ := ⟨⟨u⟩⟩
  let e : ((b.app ⟨op W⟩).toFunctor.obj yW) ≅
      ((overStackMap π).app ⟨op W⟩).toFunctor.obj eobj :=
    eqToIso (by
      change ULift.up (Discrete.mk ((b.app ⟨op W⟩).toFunctor.obj yW).down.as) =
        ULift.up (Discrete.mk (u ≫ π.left))
      exact congrArg (fun g => ULift.up (Discrete.mk g)) hcomm)
  let x₀ : (a.principalCover q).X.toSchPseudofunctor.CoGrothendieck := ⟨W, ⟨yW, eobj, e⟩⟩
  -- Unpack `hChart` at `x₀` and compose with `Y.hom`.
  obtain ⟨ρc, sectionMap, _, _, hpt⟩ :=
    MixedAssociatedBundleQuotientChart.unfold a F A X _ rep cover yr hChart
  obtain ⟨hu_eq, hcov_eq⟩ := hpt x₀
  let χ := Functor.isoWhiskerLeft
    (map (a.principalProjection q).left ⋙ map (a.toQuotient q).left)
    (actionQuotientUnderlyingTestMarking G F A).val
  have hcomp_eq : χ.hom.app x₀ ≫ (x₀.fiber.snd.down.as ≫ π.left) =
      χ.hom.app x₀ ≫ (((map (a.principalProjection q).left ⋙ map yr.left).obj x₀).fiber.down.as ≫
        Y.hom) := by
    have h1 := congrArg (· ≫ Y.hom) hcov_eq
    rw [Category.assoc] at h1
    have h2 : ∀ f : _ ⟶ X, (lift (sectionMap.app x₀ ≫
        (torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X).map
          (ρc.app ((map (a.principalProjection q).left).obj x₀))) f ≫ cover).left ≫ Y.hom =
        χ.hom.app x₀ ≫ x₀.fiber.snd.down.as ≫ π.left := by
      intro f
      rw [Over.comp_left, Category.assoc, hcovY, ← Category.assoc, ← Over.comp_left, lift_fst,
        hu_eq, Category.assoc]
    exact (h2 _).symm.trans h1
  have hcancel : x₀.fiber.snd.down.as ≫ π.left =
      ((map (a.principalProjection q).left ⋙ map yr.left).obj x₀).fiber.down.as ≫ Y.hom :=
    (cancel_epi (χ.hom.app x₀)).mp hcomp_eq
  have hnat := ((yr.left.naturality p.op.toLoc).hom.toNatTrans.app y₀).eq
  change ((yr.left.app ⟨op W⟩).toFunctor.obj yW).down.as =
    p ≫ ((yr.left.app ⟨op V⟩).toFunctor.obj y₀).down.as at hnat
  change u ≫ π.left = ((yr.left.app ⟨op W⟩).toFunctor.obj yW).down.as ≫ Y.hom at hcancel
  have _ : Flat π.left := IsFppfGTorsor.isFlat (G := G.X) (π := π)
  have _ : Surjective π.left := IsFppfGTorsor.isSurjective (G := G.X) (π := π)
  have _ : Flat p := MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_hasPullback b₀ π.left).flip inferInstance
  have _ : Surjective p := MorphismProperty.of_isPullback (P := @Surjective)
    (IsPullback.of_hasPullback b₀ π.left).flip inferInstance
  have _ : Epi p := Flat.epi_of_flat_of_surjective p
  apply (cancel_epi p).mp
  rw [hnat, Category.assoc] at hcancel
  exact (pullback.condition (f := b₀) (g := π.left)).trans hcancel

end HodgeAtoms
