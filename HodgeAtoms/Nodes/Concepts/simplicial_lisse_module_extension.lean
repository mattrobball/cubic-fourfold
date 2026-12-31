module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structureSheaf
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension.covering_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import Mathlib.CategoryTheory.Sites.Continuous

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v

/-- Smoothness of a map of algebraic spaces on representable base changes. -/
@[blueprint "smooth_algebraic_space_hom"]
def smoothSpaceHom : MorphismProperty AlgSpace.{u} := fun V W f =>
  IsRepresentableWith (HoldsViaSome @Smooth)
    (show StackInGroupoids.Hom (ofAlgSpace V) (ofAlgSpace W) from
      HodgeAtoms.Stack.ofPresheafHom f.hom)

/-- The composite of an étale map and a smooth map of algebraic spaces is smooth. -/
theorem smoothSpaceHom_precomp_etale {A B D : AlgSpace.{u}} (a : A ⟶ B) (b : B ⟶ D)
    (ha : IsEtaleSpaceHom a) (hb : smoothSpaceHom b) : smoothSpaceHom (a ≫ b) := by
  have h : HodgeAtoms.Stack.ofPresheafHom (a ≫ b).hom =
      (HodgeAtoms.Stack.ofPresheafHom a.hom).vcomp (HodgeAtoms.Stack.ofPresheafHom b.hom) :=
    strongTrans_ofPresheaf_ext _ _ fun _ _ => rfl
  change IsRepresentableWith (HoldsViaSome @Smooth) (HodgeAtoms.Stack.ofPresheafHom (a ≫ b).hom)
  rw [h]
  exact compositionRepresentableEtaleSmooth _ _ ((isEtaleSpaceHom_iff _).1 ha) hb

namespace SimplicialSpaceEtaleSite

variable {C : Type v} [SmallCategory C] (X : Cᵒᵖ ⥤ AlgSpace.{u})

/-- Include étale charts among smooth charts at every level. -/
@[blueprint "simplicial_etale_lisse_chart_inclusion"]
def etaleToLisse : SimplicialSpaceEtaleSite X ⥤ SimplicialSpaceEtaleSite X smoothSpaceHom :=
  ObjectProperty.ιOfLE
    (P := fun U : Comma (𝟭 AlgSpace.{u}) X => IsEtaleSpaceHom U.hom)
    (P' := fun U : Comma (𝟭 AlgSpace.{u}) X => smoothSpaceHom U.hom) (by
    intro U hU
    rw [isEtaleSpaceHom_iff] at hU
    refine ⟨hU.1, hU.2.1, ?_⟩
    intro T t
    obtain ⟨R, π, he⟩ := hU.2.2 T t
    let _ : Etale (yoneda.preimage (π.a ≫ R.toBase)) := he
    exact ⟨R, π, inferInstance⟩)

/-- Both sites have the same vertical étale coverings on the small charts. -/
@[blueprint "simplicial_etale_lisse_continuous"]
theorem etaleToLisse_continuous :
    (etaleToLisse X).IsContinuous (topology X) (topology X smoothSpaceHom) := by
  have hE : ∀ {A B D : AlgSpace.{u}} (a : A ⟶ B) (b : B ⟶ D),
      IsEtaleSpaceHom a → IsEtaleSpaceHom b → IsEtaleSpaceHom (a ≫ b) :=
    fun a b ha hb => isEtaleSpaceHom_comp a b ha hb
  have hS : ∀ {A B D : AlgSpace.{u}} (a : A ⟶ B) (b : B ⟶ D),
      IsEtaleSpaceHom a → smoothSpaceHom b → smoothSpaceHom (a ≫ b) :=
    fun a b ha hb => smoothSpaceHom_precomp_etale a b ha hb
  have := precoverage_isStableUnderBaseChange (X := X) (P := @IsEtaleSpaceHom) hE
  have := precoverage_hasPullbacks (X := X) (P := @IsEtaleSpaceHom) hE
  have := precoverage_isStableUnderBaseChange (X := X) (P := smoothSpaceHom) hS
  have := precoverage_hasPullbacks (X := X) (P := smoothSpaceHom) hS
  have : (precoverage X).PullbacksPreservedBy (etaleToLisse X) := by
    refine ⟨fun U R hR => ⟨fun W S f g hf hg => ?_⟩⟩
    have hR' := ((precoverage_mem_iff X @IsEtaleSpaceHom _ _).1 hR).1
    obtain ⟨Z, p, q, hw, hq, hl⟩ := exists_isPullback_left hE f g (hR' f hf).1 (hR' f hf).2
    have h := isPullback_of_left hw hq (hR' f hf).1 hl
    have h' : IsPullback ((etaleToLisse X).map p) ((etaleToLisse X).map q)
        ((etaleToLisse X).map f) ((etaleToLisse X).map g) :=
      isPullback_of_left (by rw [← Functor.map_comp, hw, Functor.map_comp]) hq (hR' f hf).1 hl
    exact preservesLimit_of_preserves_limit_cone h.isLimit
      ((isLimitMapConePullbackConeEquiv (etaleToLisse X) h.w).symm h'.isLimit)
  rw [topology_eq X @IsEtaleSpaceHom, topology_eq X smoothSpaceHom]
  refine Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy _ _ _ (fun U R hR => ?_)
  obtain ⟨h₁, h₂⟩ := (precoverage_mem_iff X @IsEtaleSpaceHom _ _).1 hR
  refine (precoverage_mem_iff X smoothSpaceHom _ _).2 ⟨?_, fun x => ?_⟩
  · rintro _ _ ⟨hu⟩
    exact h₁ _ hu
  · obtain ⟨V, f, hf, y, hy⟩ := h₂ x
    exact ⟨_, _, Presieve.map.of hf, y, hy⟩

attribute [local instance] etaleToLisse_continuous

/-- Sheafify the identity on the functions of each small chart. -/
@[blueprint "simplicial_etale_lisse_structure_map"]
def etaleToLisseStructureMap :
    ringCatSheaf (structureSheaf X) ⟶
      ((etaleToLisse X).sheafPushforwardContinuous RingCat.{max (u + 1) v}
        (topology X) (topology X smoothSpaceHom)).obj
          (ringCatSheaf (structureSheaf X smoothSpaceHom)) := by
  let j := etaleToLisse X
  let K := topology X smoothSpaceHom
  let Q := structurePresheaf X smoothSpaceHom ⋙ commRingUniverseLift.{v, u + 1}
  let T := (j.sheafPushforwardContinuous CommRingCat.{max (u + 1) v} (topology X) K).obj
    (structureSheaf X smoothSpaceHom)
  let P := structurePresheaf X ⋙ commRingUniverseLift.{v, u + 1}
  let identityOnFunctions : P ⟶ j.op ⋙ Q :=
    { app := fun _ => 𝟙 _
      naturality := fun _ _ f => (Category.comp_id (P.map f)).trans
        (Category.id_comp ((j.op ⋙ Q).map f)).symm }
  let units : P ⟶ T.obj :=
    identityOnFunctions ≫ Functor.whiskerLeft j.op (toSheafify K Q)
  let m := ((sheafificationAdjunction (topology X) CommRingCat.{max (u + 1) v}).homEquiv _ T).symm units
  exact ⟨Functor.whiskerRight m.hom (forget₂ CommRingCat RingCat)⟩

/-- Native extension of scalars from the total small étale site to its total
lisse-étale site, left adjoint to ringed restriction. -/
@[blueprint "simplicial_lisse_module_extension"]
def lisseModuleExtension :
    SheafOfModules.{max (u + 1) v} (ringCatSheaf (structureSheaf X)) ⥤
      SheafOfModules.{max (u + 1) v} (ringCatSheaf (structureSheaf X smoothSpaceHom)) := by
  let φ := etaleToLisseStructureMap X
  letI : (PresheafOfModules.pushforward.{max (u + 1) v} (F := etaleToLisse X) φ.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top φ.hom)
  letI : (SheafOfModules.pushforward.{max (u + 1) v} φ).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction φ).isRightAdjoint
  exact SheafOfModules.pullback.{max (u + 1) v} φ

end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
