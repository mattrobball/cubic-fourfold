module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuousAux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.pullbackFunctorCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open SimplicialSpaceEtaleSite

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n

set_option backward.isDefEq.respectTransparency false in
/-- The arrows of the total sites around a face square commute once their space maps do. -/
theorem totalArrow_faceSquare
    {U U' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (p : U' ⟶ U)
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    {V : Chart (U.obj n)} {V1 : Chart (U.obj k)} {W : Chart (U'.obj n)} {X : Chart (U'.obj k)}
    (a : (Incl U k).obj V1 ⟶ (Incl U n).obj V) (f : (Incl U' k).obj X ⟶ (Incl U' n).obj W)
    (h : (Incl U' n).obj W ⟶ (pullbackFunctor p).obj ((Incl U n).obj V))
    (h' : (Incl U' k).obj X ⟶ (pullbackFunctor p).obj ((Incl U k).obj V1))
    (ha : a.hom.right = φ) (hf : f.hom.right = φ)
    (hr : h.hom.right = 𝟙 n) (hr' : h'.hom.right = 𝟙 k)
    (sn : W.V ⟶ V.V) (sa : V1.V ⟶ V.V) (q : X.V ⟶ W.V) (sk : X.V ⟶ V1.V)
    (hfl : HEq f.hom.left.hom q.hom) (hal : HEq a.hom.left.hom sa.hom)
    (hn : HEq (h.hom.left.hom ≫ CategoryTheory.Limits.pullback.snd
      (p.app ((Incl U n).obj V).obj.right).hom ((Incl U n).obj V).obj.hom.hom) sn.hom)
    (hk : HEq (h'.hom.left.hom ≫ CategoryTheory.Limits.pullback.snd
      (p.app ((Incl U k).obj V1).obj.right).hom ((Incl U k).obj V1).obj.hom.hom) sk.hom)
    (hc : sk.hom ≫ sa.hom = q.hom ≫ sn.hom) :
    f ≫ h = h' ≫ (pullbackFunctor p).map a := by
  have hright : (f ≫ h).hom.right = (h' ≫ (pullbackFunctor p).map a).hom.right := by
    change f.hom.right ≫ h.hom.right = h'.hom.right ≫ a.hom.right
    rw [hf, hr, hr', ha]
    exact (Category.comp_id φ).trans (Category.id_comp φ).symm
  apply ObjectProperty.hom_ext
  apply CommaMorphism.ext
  · apply ObjectProperty.hom_ext
    apply CategoryTheory.Limits.pullback.hom_ext
    · have w1 := congrArg (fun g => InducedCategory.Hom.hom g) (f ≫ h).hom.w
      have w2 := congrArg (fun g => InducedCategory.Hom.hom g)
        (h' ≫ (pullbackFunctor p).map a).hom.w
      refine w1.trans (Eq.trans ?_ w2.symm)
      rw [hright]
    · have hs := SimplicialSpaceEtaleSite.pullbackFunctor_map_left_snd p a
      change (f.hom.left.hom ≫ h.hom.left.hom) ≫ _ =
        (h'.hom.left.hom ≫ ((pullbackFunctor p).map a).hom.left.hom) ≫ _
      have eX := congrArg (fun S : AlgSpace.{u} => S.obj) (degreeInclusion_obj_space k X)
      have eW := congrArg (fun S : AlgSpace.{u} => S.obj) (degreeInclusion_obj_space n W)
      have eV := congrArg (fun S : AlgSpace.{u} => S.obj) (degreeInclusion_obj_space n V)
      have eV1 := congrArg (fun S : AlgSpace.{u} => S.obj) (degreeInclusion_obj_space k V1)
      have hsnd := (CategoryTheory.heq_comp eX eW eV hfl hn).trans
        ((heq_of_eq hc.symm).trans (CategoryTheory.heq_comp eX eV1 eV hk hal).symm)
      refine (Category.assoc _ _ _).trans ((eq_of_heq hsnd).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (h'.hom.left.hom ≫ ·) hs.symm
  · exact hright

end HodgeAtoms.Stack
