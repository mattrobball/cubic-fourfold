module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.evaluation_lift
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.evaluation_cartesian
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Each marked point of a relative family lies over its given test coordinate. -/
theorem mixedFamilyMarked_base {B Y : Scheme.{0}} (p : Y ⟶ B) (n : ℕ) (i : Fin n)
    (V : Scheme.{0}) (y : (sliceExtension (stableMapSlicePseudofunctor p n)).obj ⟨op V⟩) :
    let ξ := y.val.fiber.obj.of.obj
    (eqToHom y.property.symm ≫ ξ.curve.marking i ≫ ξ.map ≫ pullback.fst p y.val.base.hom) ≫ p =
      SliceExtension.g (F := stableMapSlicePseudofunctor p n) y := by
  intro ξ
  have h := Over.w (markedMapMark n i y.val.fiber.obj)
  rw [markedMapMark_left] at h
  apply (cancel_epi (eqToHom (show y.val.base.left = V from y.property))).mp
  rw [eqToHom_comp_sliceExtension_g, ← Category.assoc, ← Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp]
  exact h

/-- Two Cartesian base comparisons agreeing with the same relative family at
all markings lift to Cartesian evaluation squares with the same top space. -/
theorem mixedEvaluationRoof_glue {A X X' : StackOver S} {B C W R P : Over S}
    (n e : ℕ) (M : Over W.left) (Y : Over B.left) (Z : Over C.left)
    (p : R ⟶ P) (p' : R.left ⟶ (∏ᶜ fun _ : Fin n => Z).left)
    (q : R ⟶ W) (d : W ⟶ B) (d' : W.left ⟶ C.left) (r : P ⟶ B)
    (u : M.left ⟶ Y.left) (v : M.left ⟶ Z.left)
    (hu : IsPullback u M.hom Y.hom d.left)
    (hp : IsPullback p.left q.left r.left d.left)
    (hp' : IsPullback p' q.left (∏ᶜ fun _ : Fin n => Z).hom d')
    [Flat d'] [LocallyOfFiniteType d'] [PureRelativeDimension e d']
    (π : Fin n → (R.left ⟶ M.left)) (π₁ : Fin n → (P.left ⟶ Y.left))
    (hπ : ∀ i, π i ≫ M.hom = q.left)
    (h₁ : ∀ i, p.left ≫ π₁ i = π i ≫ u)
    (h₂ : ∀ i, p' ≫ (Pi.π (fun _ : Fin n => Z) i).left = π i ≫ v)
    (k : StackOver.Hom A X) (k' : StackOver.Hom A X')
    (ev : StackOver.Hom X (Rep P))
    (ev' : StackInGroupoids.Hom X'.X (schemeStack (∏ᶜ fun _ : Fin n => Z).left))
    (a : StackInGroupoids.Hom A.X (schemeStack W.left))
    (x : StackInGroupoids.Hom X.X (schemeStack B.left))
    (x' : StackInGroupoids.Hom X'.X (schemeStack C.left))
    (hx : ev.left.vcomp (schemeStackMap r.left) = x)
    (hx' : ev'.vcomp (schemeStackMap (∏ᶜ fun _ : Fin n => Z).hom) = x')
    (hk : IsTwoCartesian k.left a x (schemeStackMap d.left))
    (hk' : IsTwoCartesian k'.left a x' (schemeStackMap d'))
    (Φ : A.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor M.hom n))
    (hΦ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor M.hom n)) ≅ a)) :
    let mark := fun (i : Fin n) (V : Scheme.{0}) (t : A.X.toSchPseudofunctor.obj ⟨op V⟩) =>
      let y := (Φ.app ⟨op V⟩).toFunctor.obj t
      let ξ := y.val.fiber.obj.of.obj
      eqToHom y.property.symm ≫ ξ.curve.marking i ≫ ξ.map ≫ pullback.fst M.hom y.val.base.hom
    (∀ i V t, (((k.left.vcomp ev.left).app ⟨op V⟩).toFunctor.obj t).down.as ≫ π₁ i = mark i V t ≫ u) →
    (∀ i V t, (((k'.left.vcomp ev').app ⟨op V⟩).toFunctor.obj t).down.as ≫
      (Pi.π (fun _ : Fin n => Z) i).left = mark i V t ≫ v) →
    ∃ w : StackOver.Hom A (Rep R),
      IsTwoCartesian k.left w.left ev.left (schemeStackMap p.left) ∧
      IsTwoCartesian k'.left w.left ev' (schemeStackMap p') := by
  intro mark hm hm'
  obtain ⟨w,wb,wp,sq⟩ := mixedEvaluationLift p q r d hp k ev a x hx hk
  refine ⟨w,sq,(mixedEvaluationCartesian_of_projections n e Z p' q.left d' hp'
    k'.left w.left ev' a x' wb hx' hk' ?_).1⟩
  intro i
  refine strongTrans_eq_of_pt (P := yoneda.obj Z.left) ?_
  intro V t
  let z : V ⟶ R.left := ((w.left.app ⟨op V⟩).toFunctor.obj t).down.as
  have hz : z ≫ p.left = (((k.left.vcomp ev.left).app ⟨op V⟩).toFunctor.obj t).down.as :=
    congrArg (fun f : StackInGroupoids.Hom A.X (schemeStack P.left) =>
      ((f.app ⟨op V⟩).toFunctor.obj t).down.as) wp
  have hb : z ≫ q.left = ((a.app ⟨op V⟩).toFunctor.obj t).down.as :=
    congrArg (fun f : StackInGroupoids.Hom A.X (schemeStack W.left) =>
      ((f.app ⟨op V⟩).toFunctor.obj t).down.as) wb
  have hv : z ≫ π i = mark i V t := by
    apply hu.hom_ext
    · rw [Category.assoc, ← h₁, ← Category.assoc, hz, hm]
    · rw [Category.assoc, hπ, hb]
      refine Eq.trans ?_ (mixedFamilyMarked_base M.hom n i V ((Φ.app ⟨op V⟩).toFunctor.obj t)).symm
      exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W.left) (X := op V)
        ((hΦ.some.hom.as.app ⟨op V⟩).toNatTrans.app t)).symm
  change (((k'.left.vcomp ev').app ⟨op V⟩).toFunctor.obj t).down.as ≫
    (Pi.π (fun _ : Fin n => Z) i).left = (z ≫ p') ≫ (Pi.π (fun _ : Fin n => Z) i).left
  rw [Category.assoc z p', h₂ i, ← Category.assoc z, hv]
  exact hm' i V t

end HodgeAtoms.Stack
