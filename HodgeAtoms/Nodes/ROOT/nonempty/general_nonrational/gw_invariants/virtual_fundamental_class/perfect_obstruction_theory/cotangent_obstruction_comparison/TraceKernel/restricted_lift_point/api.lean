module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPoint
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftClassesRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.restriction_snd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.IsomorphismClasses
public meta import HodgeAtoms.Blueprint.Attr
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))
set_option quotPrecheck false in
local notation "LiftOf" i:max p:max g:max h:max γ:max T:max T':max =>
  squareZeroLiftCategory i p (TestPoint g T) (TestPoint h T')
    (squareZeroFibreComparison i p g h γ)
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] squareZeroFibreComparison squareZeroLiftingCellPullback

/-- The representative of a pulled lift at the identity of the new thickening
has the original moduli point restricted along the base map. Its comparison
is the naturality cell followed by the restricted comparison and the
canonical identification of the base points. -/
theorem traceKernel_restricted_lift_point
    {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b) (p : StackInGroupoids.Hom X S)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h) (x : LiftOf i p g h γ T T') :
    let gu : Rep U ⟶ X.toSchPseudofunctor := schemeStackMap a ≫ g
    let hu : Rep U' ⟶ S.toSchPseudofunctor := schemeStackMap b ≫ h
    let γu := squareZeroLiftingCellPullback (X := X) (S := S) (i := i) (j := j) (a := a) (b := b) w p g h γ
    let D := squareZeroLiftCategory j p (TestPoint gu U) (TestPoint hu U')
      (squareZeroFibreComparison (X := X) (S := S) (T := U) (T' := U') j p gu hu γu)
    let I : (Rep T').obj ⟨op T'⟩ := ULift.up (Discrete.mk (𝟙 T'))
    let J : (Rep U').obj ⟨op U'⟩ := ULift.up (Discrete.mk (𝟙 U'))
    let e : (component (schemeStackMap b) U').obj J ≅ (restrict (schemeStack T') b).obj I :=
      eqToIso (congrArg (fun f : U' ⟶ T' => ULift.up (Discrete.mk f))
        ((Category.id_comp b).trans (Category.comp_id b).symm))
    let η := (CategoricalPullback.π₂ (component p T) (restrict S i)).mapIso x.iso
    let β := (Cat.Hom.toNatIso (p.naturality b.op.toLoc)).app x.fst ≪≫
      (restrict S b).mapIso η ≪≫ ((Cat.Hom.toNatIso (h.naturality b.op.toLoc)).app I).symm ≪≫
        (component h U').mapIso e.symm
    let pt : CategoricalPullback (component p U') (component hu U') :=
      ⟨(restrict X b).obj x.fst, J, β⟩
    ∃ y : D.α, squareZeroLiftClassesPullback (X := X) (S := S) (i := i) (j := j) (a := a) (b := b) w p g h γ
        (Quotient.mk (isIsomorphicSetoid (LiftOf i p g h γ T T').α) x) =
          Quotient.mk (isIsomorphicSetoid D.α) y ∧
        squareZeroBaseChangedLiftPoint (X := X) (S := S) j p gu hu γu y = pt := by
  intro gu hu γu D I J e η β pt
  let A := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    (squareZeroLiftComparisonSquare j p)
  let d := (squareZeroLiftingDiagramRestriction w p).obj
    ⟨TestPoint g T, TestPoint h T', squareZeroFibreComparison i p g h γ⟩
  let z : CategoricalPullback A ((Functor.const (Discrete PUnit.{1})).obj d) :=
    ⟨(restrict X b).obj x.fst, x.snd,
      ((squareZeroLiftComparisonRestrictionIso w p).app x.fst).symm ≪≫
        (squareZeroLiftingDiagramRestriction w p).mapIso x.iso⟩
  let c := squareZeroLiftingDiagramEvaluationIso (X := X) (S := S) (i := i) (j := j) (a := a) (b := b) w p g h γ
  let y : D.α := ⟨z.fst, z.snd, z.iso ≪≫ c⟩
  refine ⟨y, ?_, ?_⟩
  · dsimp only [squareZeroLiftClassesPullback]
    rw [squareZeroLiftClassesRestriction_mk w p (TestPoint g T) (TestPoint h T')
      (squareZeroFibreComparison i p g h γ) x]
    exact Functor.isomorphismClasses_map_mk _ _
  · have hβ : ((CategoricalPullback.π₂ (component p U) (restrict S j)).mapIso y.iso).hom = β.hom := by
      change ((((squareZeroLiftComparisonRestrictionIso w p).inv.app x.fst).snd ≫
        ((squareZeroLiftingDiagramRestriction w p).map x.iso.hom).snd) ≫ c.hom.snd) = _
      rw [squareZeroLiftComparisonRestrictionIso_inv_app_snd, squareZeroLiftingDiagramRestriction_map_snd]
      simp only [β, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
        Cat.Hom.toNatIso_hom, Category.assoc]
      rfl
    change (⟨(restrict X b).obj x.fst, J,
      (CategoricalPullback.π₂ (component p U) (restrict S j)).mapIso y.iso⟩ :
      CategoricalPullback (component p U') (component hu U')) = pt
    exact congrArg (fun k => (⟨(restrict X b).obj x.fst, J, k⟩ :
      CategoricalPullback (component p U') (component hu U'))) (Iso.ext hβ)

end HodgeAtoms.Stack
