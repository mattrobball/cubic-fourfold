module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality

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


/-- Pasting section pairs composes their underlying space maps. -/
theorem etaleCompositeSectionPair_fst
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Site(X)) (U : Site(Y)) (W : Site(Z))
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (t : (sectionPairPresheaf g U hY hZ).obj (op W)) :
    (etaleCompositeSectionPair f g hX hY hZ V U W s t).1 = t.1 ≫ s.1 := by
  rfl

set_option maxHeartbeats 1800000 in
/-- Pasting section pairs is natural on the source chart and dinatural on the
intermediate chart used for the composition. -/
@[blueprint "etale_composite_section_pair_naturality"]
theorem etaleCompositeSectionPairNaturality
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (V : Site(X)) :
    (∀ (U : Site(Y)) (s : (sectionPairPresheaf f V hX hY).obj (op U))
      {W W' : Site(Z)ᵒᵖ} (b : W ⟶ W')
      (t : (sectionPairPresheaf g U hY hZ).obj W),
      etaleCompositeSectionPair f g hX hY hZ V U W'.unop s
          ((sectionPairPresheaf g U hY hZ).map b t) =
        (sectionPairPresheaf (g.vcomp f) V hX hZ).map b
          (etaleCompositeSectionPair f g hX hY hZ V U W.unop s t)) ∧
    (∀ {U U' : Site(Y)ᵒᵖ} (b : U ⟶ U')
      (s : (sectionPairPresheaf f V hX hY).obj U)
      (W : Site(Z)) (t : (sectionPairPresheaf g U'.unop hY hZ).obj (op W)),
      etaleCompositeSectionPair f g hX hY hZ V U'.unop W
          ((sectionPairPresheaf f V hX hY).map b s) t =
        etaleCompositeSectionPair f g hX hY hZ V U.unop W s
          (((sectionPairFunctor g hY hZ).map b.unop).hom.app (op W) t)) := by
  have hcomp_app :
      ∀ (U : Site(Y)) (W : Site(Z))
        (s : (sectionPairPresheaf f V hX hY).obj (op U))
        (t : (sectionPairPresheaf g U hY hZ).obj (op W))
        (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (x : (ofAlgSpace W.V).toSchPseudofunctor.obj T),
        ((etaleCompositeSectionPair f g hX hY hZ V U W s t).2.hom.as.app T).toNatTrans.app x =
          (s.2.hom.as.app T).toNatTrans.app
              (ULift.up (Discrete.mk (t.1.hom.app T.as x.down.as))) ≫
            (f.app T).toFunctor.map ((t.2.hom.as.app T).toNatTrans.app x) := by
    intro U W s t T x
    unfold etaleCompositeSectionPair
    dsimp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.symm_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.Hom₂.comp_app]
    erw [Cat.whiskerRight_app, Cat.associator_hom_app, Cat.whiskerLeft_app,
      Cat.associator_inv_app, Cat.whiskerRight_app, Cat.associator_hom_app]
    have hdisc : ∀ {a : (ofAlgSpace V.V).toSchPseudofunctor.obj T} (m : a ⟶ a), m = 𝟙 a := by
      rintro ⟨⟨a⟩⟩ ⟨⟨_⟩⟩
      rfl
    have h1 :
        (((CategoryTheory.Pseudofunctor.ofPresheafMapComp t.1.hom s.1.hom).hom.as.app
            T).toNatTrans.app x) =
          𝟙 (((HodgeAtoms.Stack.ofPresheafHom (t.1.hom ≫ s.1.hom)).app T).toFunctor.obj x) :=
      hdisc _
    erw [h1, CategoryTheory.Functor.map_id, eqToHom_refl, eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.id_comp, Category.comp_id, Category.id_comp]
    rfl
  refine ⟨?_, ?_⟩
  · rintro U s ⟨W⟩ ⟨W'⟩ b t
    refine Sigma.ext (Category.assoc b.unop.φ t.1 s.1) (heq_of_eq ?_)
    ext T x
    dsimp only [unop_op]
    rw [hcomp_app U W' s ((sectionPairPresheaf g U hY hZ).map b t) T x]
    change (s.2.hom.as.app T).toNatTrans.app
          (ULift.up (Discrete.mk (t.1.hom.app T.as (b.unop.φ.hom.app T.as x.down.as)))) ≫
        (f.app T).toFunctor.map
          ((t.2.hom.as.app T).toNatTrans.app
              (ULift.up (Discrete.mk (b.unop.φ.hom.app T.as x.down.as))) ≫
            (g.app T).toFunctor.map (b.unop.α T.as x.down.as).inv) =
      ((etaleCompositeSectionPair f g hX hY hZ V U W s t).2.hom.as.app T).toNatTrans.app
          (ULift.up (Discrete.mk (b.unop.φ.hom.app T.as x.down.as))) ≫
        ((g.vcomp f).app T).toFunctor.map (b.unop.α T.as x.down.as).inv
    rw [hcomp_app U W s t T (ULift.up (Discrete.mk (b.unop.φ.hom.app T.as x.down.as)))]
    erw [(f.app T).toFunctor.map_comp, Category.assoc]
    rfl
  · rintro ⟨U⟩ ⟨U'⟩ b s W t
    refine Sigma.ext (Category.assoc t.1 b.unop.φ s.1).symm (heq_of_eq ?_)
    ext T x
    dsimp only [unop_op]
    rw [hcomp_app U' W ((sectionPairPresheaf f V hX hY).map b s) t T x,
      hcomp_app U W s (((sectionPairFunctor g hY hZ).map b.unop).hom.app (op W) t) T x]
    change ((s.2.hom.as.app T).toNatTrans.app
            (ULift.up (Discrete.mk (b.unop.φ.hom.app T.as (t.1.hom.app T.as x.down.as)))) ≫
          (f.app T).toFunctor.map (b.unop.α T.as (t.1.hom.app T.as x.down.as)).inv) ≫
        (f.app T).toFunctor.map ((t.2.hom.as.app T).toNatTrans.app x) =
      (s.2.hom.as.app T).toNatTrans.app
          (ULift.up (Discrete.mk (b.unop.φ.hom.app T.as (t.1.hom.app T.as x.down.as)))) ≫
        (f.app T).toFunctor.map
          ((b.unop.α T.as (t.1.hom.app T.as x.down.as)).inv ≫
            (t.2.hom.as.app T).toNatTrans.app x)
    erw [(f.app T).toFunctor.map_comp, Category.assoc]
    rfl

end HodgeAtoms.Stack
