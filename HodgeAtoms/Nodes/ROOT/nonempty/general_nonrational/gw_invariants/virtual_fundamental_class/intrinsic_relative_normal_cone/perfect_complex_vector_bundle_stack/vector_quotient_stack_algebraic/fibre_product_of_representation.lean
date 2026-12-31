module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_iso_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fin_indexed_product_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The 2-fibre product of two maps from schemes, from a representation by a scheme
-/

public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A representation of the 2-fibre product of `a` and `t` by the scheme `V` gives an equivalence
from the stack of `V` to the 2-fibre product of any map isomorphic to `a` with `t`. -/
@[blueprint "scheme_fibre_product_of_space_representation"]
theorem schemeFibreProduct_of_spaceRep {G : SchPseudofunctor.{u}} {U T V : Scheme.{u}}
    {a a' : (schemeStack U).toSchPseudofunctor ⟶ G}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G} (iso : a ≅ a') (R : SpaceRep a t)
    (E : R.space ≅ yoneda.obj V) (g₁ : V ⟶ U) (g₂ : V ⟶ T)
    (h₁ : E.inv ≫ R.toSource = yoneda.map g₁) (h₂ : E.inv ≫ R.toBase = yoneda.map g₂) :
    ∃ e : Bicategory.Equivalence (schemeStack V).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} a' t),
      Nonempty (e.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a' t ≅ schemeStackMap g₁) ∧
      Nonempty (e.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a' t ≅ schemeStackMap g₂) := by
  let e₁ : Bicategory.Equivalence (schemeStack V).toSchPseudofunctor
      (Pseudofunctor.ofPresheaf.{u + 1} R.space) := presheafIsoEquiv E.symm
  obtain ⟨e₃, fst₃, snd₃, -⟩ := twoFibreProductLeftEquiv a a' t
    (Bicategory.Equivalence.id _) (Bicategory.leftUnitor _ ≪≫ iso.symm)
  have hcomp : ∀ {Y : Scheme.{u}} (f : R.space ⟶ yoneda.obj Y) (g : V ⟶ Y),
      E.inv ≫ f = yoneda.map g →
      Nonempty (e₁.hom ≫ ofPresheafHom f ≅ schemeStackMap g) := by
    intro Y f g hfg
    have he : e₁.hom = (Pseudofunctor.ofPresheafMap.{u + 1} E.inv :) := presheafIsoEquiv_hom _
    have hg : (Pseudofunctor.ofPresheafMap.{u + 1} (E.inv ≫ f) :) = schemeStackMap g := by
      rw [hfg, schemeStackMap_def]
    exact ⟨eqToIso (congrArg (· ≫ ofPresheafHom f) he) ≪≫
      (Pseudofunctor.ofPresheafMapComp.{u + 1} E.inv f).symm ≪≫ eqToIso hg⟩
  obtain ⟨c₁⟩ := hcomp R.toSource g₁ h₁
  obtain ⟨c₂⟩ := hcomp R.toBase g₂ h₂
  refine ⟨(e₁.trans R.bicategoricalEquivalence).trans e₃, ⟨?_⟩, ⟨?_⟩⟩
  · exact Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (fst₃ ≪≫ Bicategory.rightUnitor _) ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (SpaceRep.bicategoricalEquivalenceToSource R) ≪≫ c₁
  · exact Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ snd₃ ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (SpaceRep.bicategoricalEquivalenceToBase R) ≪≫ c₂

end HodgeAtoms.Stack
