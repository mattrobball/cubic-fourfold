module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair

import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.alg_space_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

public noncomputable section

open CategoryTheory.Limits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
/-- A self-relation over a thin groupoid computes the ordinary fibre product
when equal images in the space give isomorphic images in the groupoid. -/
theorem atlasSelfPullback_of_pointwise {U V W : AlgSpace.{u}}
    (j s : W ⟶ U) (t : U ⟶ V) (hw : j ≫ t = s ≫ t)
    {G : SchPseudofunctor.{u}} (q : (ofAlgSpace U).toSchPseudofunctor ⟶ G)
    (ht : ∀ T : Scheme.{u}ᵒᵖ, Quiver.IsThin (G.obj ⟨T⟩))
    (hq : ∀ (T : Scheme.{u}ᵒᵖ) (x y : U.obj.obj T), t.hom.app T x = t.hom.app T y →
      Nonempty ((q.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (q.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y))))
    (P : TwoCartesianSquare q q) (e : P.apex = (ofAlgSpace W).toSchPseudofunctor)
    (ej : P.fst ≍ SpaceMap j) (es : P.snd ≍ SpaceMap s) :
    @IsTwoCartesian (ofAlgSpace W) (ofAlgSpace U) (ofAlgSpace U) (ofAlgSpace V)
      (SpaceMap s) (SpaceMap j) (SpaceMap t) (SpaceMap t) := by
  rcases P with ⟨_, _, _, F, a, b, cell, hL⟩
  change F = _ at e
  subst F
  cases eq_of_heq ej
  cases eq_of_heq es
  have hwP : j.hom ≫ t.hom = s.hom ≫ t.hom := congrArg (·.hom) hw
  have hP_pt : ∀ T : Scheme.{u}ᵒᵖ,
      IsPullback (j.hom.app T) (s.hom.app T) (t.hom.app T) (t.hom.app T) := by
    intro T
    let L := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (q.app ⟨T⟩).toFunctor (q.app ⟨T⟩).toFunctor
      ((ofAlgSpace W).toSchPseudofunctor.obj ⟨T⟩)).obj
      { fst := ((SpaceMap j).app ⟨T⟩).toFunctor
        snd := ((SpaceMap s).app ⟨T⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨T⟩) }
    have : L.IsEquivalence := hL T
    have := ht T
    refine (Types.isPullback_iff _ _ _ _).2 ⟨congrArg (fun f => f.app T) hwP, ?_, ?_⟩
    · intro p₁ p₂ ⟨hjEq, hsEq⟩
      let f₁ : ((SpaceMap j).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk p₁)) ⟶
          ((SpaceMap j).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk p₂)) :=
        homOfEq U.obj (T := T.unop) hjEq
      let f₂ : ((SpaceMap s).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk p₁)) ⟶
          ((SpaceMap s).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk p₂)) :=
        homOfEq U.obj (T := T.unop) hsEq
      let kL : L.obj (ULift.up (Discrete.mk p₁)) ⟶
          L.obj (ULift.up (Discrete.mk p₂)) :=
        ⟨f₁, f₂, Subsingleton.elim _ _⟩
      exact hom_eq W.obj (T := T.unop) (L.preimage kL)
    · intro un vm heq
      let z : CategoricalPullback (q.app ⟨T⟩).toFunctor (q.app ⟨T⟩).toFunctor :=
        ⟨ULift.up (Discrete.mk un), ULift.up (Discrete.mk vm), (hq T un vm heq).some⟩
      let pObj := L.objPreimage z
      let e : L.obj pObj ≅ z := L.objObjPreimageIso z
      refine ⟨pObj.down.as, ?_, ?_⟩
      · exact hom_eq U.obj (T := T.unop) e.hom.fst
      · exact hom_eq U.obj (T := T.unop) e.hom.snd
  have hp : IsPullback j.hom s.hom t.hom t.hom :=
    IsPullback.of_isLimit (evaluationJointlyReflectsLimits
      (PullbackCone.mk j.hom s.hom hwP) (fun T =>
        (isLimitMapConePullbackConeEquiv ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj T) hwP).symm
          (hP_pt T).isLimit))
  exact algSpacePullbackIsTwoCartesian hp.flip

end HodgeAtoms.Stack
