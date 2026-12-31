module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
open Bicategory
open scoped Bicategory

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor

variable {X Y Z : StackInGroupoids.{u}}

/-- At a point `x` of `W`, the 2-cell of a pasted section pair is the 2-cell of `s` at the image
of `x`, followed by `f` applied to the 2-cell of `t` at `x`. -/
theorem etaleCompositeSectionPair_snd_app
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Site(X)) (U : Site(Y)) (W : Site(Z))
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (t : (sectionPairPresheaf g U hY hZ).obj (op W))
    (T : LocallyDiscrete AlgebraicGeometry.Schemeᵒᵖ)
    (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T) :
    ((etaleCompositeSectionPair f g hX hY hZ V U W s t).2.hom.as.app T).toNatTrans.app x =
      (s.2.hom.as.app T).toNatTrans.app
          (ULift.up (Discrete.mk (t.1.hom.app T.as x.down.as))) ≫
        (f.app T).toFunctor.map ((t.2.hom.as.app T).toNatTrans.app x) := by
  let κ := ((CategoryTheory.Pseudofunctor.ofPresheafMapComp t.1.hom s.1.hom).hom.as.app
    T).toNatTrans.app x
  have hκ : κ = 𝟙 _ := Subsingleton.elim
    (α := (Discrete.mk (s.1.hom.app T.as (t.1.hom.app T.as x.down.as)) ⟶
      Discrete.mk (s.1.hom.app T.as (t.1.hom.app T.as x.down.as)))) _ _
  have key :
      ((etaleCompositeSectionPair f g hX hY hZ V U W s t).2.hom.as.app T).toNatTrans.app x =
      (V.v.app T).toFunctor.map κ ≫ 𝟙 _ ≫
        (s.2.hom.as.app T).toNatTrans.app
            (ULift.up (Discrete.mk (t.1.hom.app T.as x.down.as))) ≫
          𝟙 _ ≫ (f.app T).toFunctor.map ((t.2.hom.as.app T).toNatTrans.app x) ≫ 𝟙 _ := rfl
  rw [key, hκ]
  erw [CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).trans ((Category.id_comp _).trans
    (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))))

/-- The 2-cell of a pasting whose first pair was postcomposed along `a` is the inverse 2-cell of
`a` followed by the 2-cell of the original pasting. -/
theorem etaleCompositeSectionPair_postcomposition_snd_app
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {V V' : Site(X)} (a : V ⟶ V') (U : Site(Y)) (W : Site(Z))
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (t : (sectionPairPresheaf g U hY hZ).obj (op W))
    (T : LocallyDiscrete AlgebraicGeometry.Schemeᵒᵖ)
    (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T) :
    ((etaleCompositeSectionPair f g hX hY hZ V' U W
        (((sectionPairFunctor f hX hY).map a).hom.app (op U) s) t).2.hom.as.app T).toNatTrans.app x =
      (a.α T.as (s.1.hom.app T.as (t.1.hom.app T.as x.down.as))).inv ≫
        ((etaleCompositeSectionPair f g hX hY hZ V U W s t).2.hom.as.app T).toNatTrans.app x := by
  refine (etaleCompositeSectionPair_snd_app f g hX hY hZ V' U W
    (((sectionPairFunctor f hX hY).map a).hom.app (op U) s) t T x).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    (etaleCompositeSectionPair_snd_app f g hX hY hZ V U W s t T x).symm)
  exact Category.assoc _ _ _

/-- Pasting section pairs commutes with postcomposition along an arrow of charts on `X`. -/
@[blueprint "etale_composite_section_pair_postcomposition"]
theorem etaleCompositeSectionPair_postcomposition
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {V V' : Site(X)} (a : V ⟶ V') (U : Site(Y)) (W : Site(Z))
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (t : (sectionPairPresheaf g U hY hZ).obj (op W)) :
    etaleCompositeSectionPair f g hX hY hZ V' U W
        (((sectionPairFunctor f hX hY).map a).hom.app (op U) s) t =
      ((sectionPairFunctor (g.vcomp f) hX hZ).map a).hom.app (op W)
        (etaleCompositeSectionPair f g hX hY hZ V U W s t) := by
  refine Sigma.ext (Category.assoc t.1 s.1 a.φ).symm (heq_of_eq ?_)
  ext T x
  exact etaleCompositeSectionPair_postcomposition_snd_app f g hX hY hZ a U W s t T x

end HodgeAtoms.Stack
