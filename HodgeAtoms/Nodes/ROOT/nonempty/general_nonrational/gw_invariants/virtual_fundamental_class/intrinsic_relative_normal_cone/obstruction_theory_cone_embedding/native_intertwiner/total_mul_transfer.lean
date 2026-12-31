module

public import Mathlib.CategoryTheory.EqToHom
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)

namespace HodgeAtoms.Stack

/-- In a total category, composition as given by the category structure of the total category and
composition as given by its category instance are the same. Rewriting with this puts two
statements into one written form, so that they can be compared without unfolding composition. -/
theorem coGrothendieck_comp_eq_category {C : Type*} [Category* C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {x y z : F.CoGrothendieck} (f : x ⟶ y)
    (g : y ⟶ z) :
    @CategoryStruct.comp _ Pseudofunctor.CoGrothendieck.categoryStruct x y z f g =
      @CategoryStruct.comp _
        (@Category.toCategoryStruct _ Pseudofunctor.CoGrothendieck.category) x y z f g :=
  rfl

/-- An arrow can be moved to objects equal to its ends. -/
theorem exists_heq_hom {F : Type*} [Category* F] {a b a' b' : F} (g : a' ⟶ b') (ha : a = a')
    (hb : b = b') : ∃ f : a ⟶ b, HEq f g := by
  subst ha hb
  exact ⟨g, HEq.rfl⟩

/-- An arrow which is an identity up to equalities of its ends is an equality arrow. -/
theorem eq_eqToHom_of_heq_id {F : Type*} [Category* F] {a b c : F} (h : a = b) (hc : a = c)
    {f : a ⟶ b} (hf : HEq f (𝟙 c)) : f = eqToHom h := by
  subst h hc
  exact eq_of_heq hf

/-- A functor preserves heterogeneous equality of arrows whose endpoint objects are equal. -/
theorem heq_functor_map {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {x x' y y' : C} (hx : x = x') (hy : y = y') {f : x ⟶ y} {g : x' ⟶ y'} (hfg : HEq f g) :
    HEq (F.map f) (F.map g) := by
  subst hx hy
  obtain rfl := eq_of_heq hfg
  exact HEq.rfl

set_option quotPrecheck false in
/-- The projection of an arrow between scalar-domain points that agrees with the inclusion of a
scalar-point arrow is heterogeneously equal to the equivariance comparison at the corresponding
source point. -/
theorem heq_map_scalarPointMap_equivariance
    {C : Type 1} [Category.{0} C] {R : Cᵒᵖ ⥤ CommRingCat.{1}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2}}
    {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {DP : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2}}
    {γLP : DP ⟶ totalStack P} {Fₑ : totalStack P ⟶ totalStack Q}
    {Dₑ : DP ⟶ TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
      (scalarProdSnd R X) (totalStackProj Q)}
    {γLQ : TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
      (scalarProdSnd R X) (totalStackProj Q) ⟶ totalStack Q}
    (i : γLP ≫ Fₑ ≅ Dₑ ≫ γLQ)
    {b : C} {a : DP.obj ⟨op b⟩} {s : R.obj (op b)}
    {u' : DP.CoGrothendieck} {v' : (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
      (scalarProdSnd R X) (totalStackProj Q)).CoGrothendieck}
    {arr : (map Dₑ).obj u' ⟶ v'}
    (hx : (map Dₑ).obj u' = (ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q)) b).obj
      (CategoricalPullback.mk (Discrete.mk s,
        (((γLP ≫ Fₑ).app ⟨op b⟩).toFunctor.obj a).base)
        (((γLP ≫ Fₑ).app ⟨op b⟩).toFunctor.obj a) (Iso.refl _)))
    (hy : v' = (ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q)) b).obj
      (CategoricalPullback.mk (Discrete.mk s,
        (((Dₑ ≫ γLQ).app ⟨op b⟩).toFunctor.obj a).base)
        (((Dₑ ≫ γLQ).app ⟨op b⟩).toFunctor.obj a) (Iso.refl _)))
    (harr : HEq arr ((ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q)) b).map
      (scalarPointMap ⟨op b⟩ s ((i.hom.as.app ⟨op b⟩).toNatTrans.app a)))) :
    HEq ((map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q))).map arr)
      ((coGrothendieckMapIso i).hom.app (⟨b, a⟩ : DP.CoGrothendieck)) := by
  have h1 : HEq ((map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q))).map arr)
      ((map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q))).map
        ((ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
            (scalarProdSnd R X) (totalStackProj Q)) b).map
          (scalarPointMap ⟨op b⟩ s ((i.hom.as.app ⟨op b⟩).toNatTrans.app a)))) :=
    heq_functor_map (map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd R X) (totalStackProj Q))) hx hy harr
  have h2 : (map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q))).map
        ((ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
            (scalarProdSnd R X) (totalStackProj Q)) b).map
          (scalarPointMap ⟨op b⟩ s ((i.hom.as.app ⟨op b⟩).toNatTrans.app a))) =
      (ι (totalStack Q) b).map ((i.hom.as.app ⟨op b⟩).toNatTrans.app a) :=
    coGrothendieck_map_ι_map _ _ _
  have h3 : (coGrothendieckMapIso i).hom.app (⟨b, a⟩ : DP.CoGrothendieck) =
      (ι (totalStack Q) b).map ((i.hom.as.app ⟨op b⟩).toNatTrans.app a) :=
    coGrothendieckMapIso_hom_app i _
  exact (h1.trans (heq_of_eq h2)).trans (heq_of_eq h3.symm)

end HodgeAtoms.Stack
