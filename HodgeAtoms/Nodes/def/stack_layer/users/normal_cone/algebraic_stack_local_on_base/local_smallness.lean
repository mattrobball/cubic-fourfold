module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_chart_bound
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_charts_etale_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_homs_cover_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_two_yoneda
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The fibrewise equivalences and the étale covering charts imply that every category E(S) is
locally small. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness"]
theorem fibres_locallySmall_of_etale_local_data
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) {I : Type u} (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (E : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1})
    (hEgrp : ∀ S : Scheme.{u}, IsGroupoid (E.obj ⟨op S⟩))
    (hEstk : E.IsStack Scheme.fppfTopology)
    (π : E ⟶ X.toSchPseudofunctor.comp catULift.{u + 1})
    (A : I → StackInGroupoids.{u}) (hA : ∀ i, IsAlgebraicStack (A i))
    (a : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶ E)
    (b : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶
      (schemeStack (V i)).toSchPseudofunctor.comp catULift.{u + 1})
    (θ : ∀ i, a i ≫ π ≅ b i ≫ liftStrongTrans (v i))
    (hcart : ∀ (i : I) (S : Scheme.{u}),
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
        (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩)).obj
        ({ fst := ((a i).app ⟨op S⟩).toFunctor
           snd := ((b i).app ⟨op S⟩).toFunctor
           iso := by
             let e := Cat.Hom.toNatIso ((TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{u + 1, u + 1} (⟨op S⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)).map₂Iso (θ i))
             exact e } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
            (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩))).IsEquivalence) :
    ∀ S : Scheme.{u}, LocallySmall.{u} (E.obj ⟨op S⟩) := by
  intro S
  refine ⟨fun x y => ?_⟩
  -- Two-Yoneda: the object π_S(y) of X(S) is presented by a morphism of stacks t : h_S ⟶ X.
  obtain ⟨t, ht⟩ := twoYoneda_exists ((π.app ⟨op S⟩).toFunctor.obj y)
  -- The charts give an étale cover of S over which t is trivialized.
  obtain ⟨J, U, f, _hetale, hcover, htriv⟩ :=
    etale_trivializingCover_of_joint V v hv_etale t (fun xT => hv_joint S t xT)
  have hpre : E.IsPrestack Scheme.fppfTopology := hEstk.toIsPrestack
  -- The categorical pullbacks of π_S and the chart maps are locally small: they are equivalent
  -- to the fibres of the algebraic stacks A_i, whose hom types live in Type u.
  have hP : ∀ (i : I) (S : Scheme.{u}), LocallySmall.{u}
      (CategoryTheory.Limits.CategoricalPullback (π.app ⟨op S⟩).toFunctor
        ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor) := by
    intro i S
    set F := (CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
      (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩)).obj
      ({ fst := ((a i).app ⟨op S⟩).toFunctor
         snd := ((b i).app ⟨op S⟩).toFunctor
         iso := by
           let e := Cat.Hom.toNatIso ((TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{u + 1, u + 1} (⟨op S⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)).map₂Iso (θ i))
           exact e }) with hFdef
    haveI hF : F.IsEquivalence := hcart i S
    have hAsmall : LocallySmall.{u} (ULiftHom.{u + 1}
        ((A i).toSchPseudofunctor.obj ⟨op S⟩)) :=
      (locallySmall_congr ULiftHom.equiv).1 (locallySmall_self _)
    exact (locallySmall_congr F.asEquivalence).1 hAsmall
  -- Over each cover member the hom set is small: y|_{U j} is chart-trivialized by composing
  -- the naturality of π, the Two-Yoneda compatibility of t, and the chart trivialization.
  have hsmall : ∀ j, Small.{u} (((E.map (f j).op.toLoc).toFunctor.obj x) ⟶
      ((E.map (f j).op.toLoc).toFunctor.obj y)) := by
    intro j
    obtain ⟨i, w, ⟨hiso⟩⟩ := htriv j
    obtain ⟨hiso2⟩ := ht (U j) (f j)
    refine hom_small_of_chart_object V v E π (S := U j) _ _
      (fun i => hP i (U j)) ⟨i, ⟨_, w, ?_⟩, rfl⟩
    exact ((Cat.Hom.toNatIso (π.naturality (f j).op.toLoc)).app y).trans
      (hiso2.symm.trans hiso)
  -- The restrictions along the cover are jointly injective (E is a prestack), and a product of
  -- u-small types indexed by a type in universe u is u-small.
  haveI hprod : Small.{u} (∀ j, ((E.map (f j).op.toLoc).toFunctor.obj x) ⟶
      ((E.map (f j).op.toLoc).toFunctor.obj y)) :=
    Small.mk' (Equiv.piCongrRight fun _ => equivShrink _)
  refine small_of_injective
    (f := fun (φ : x ⟶ y) j => (E.map (f j).op.toLoc).toFunctor.map φ) ?_
  intro φ ψ h
  exact hom_ext_of_cover E Scheme.fppfTopology hpre U f hcover φ ψ
    (fun j => congrFun h j)

end HodgeAtoms.Stack
