module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.algebraic_space_etale_site
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}

/-- Degreewise pullback on small étale sites: for a map `a : X ⟶ Y` of
semisimplicial algebraic spaces and a degree `n`, the functor from the small
étale site of `Y.obj n` to that of `X.obj n` sending an étale object `W` over
`Y.obj n` to the pullback `X.obj n ×_{Y.obj n} W` with its first projection,
and a morphism to the induced pullback morphism. -/
@[blueprint "simplicial_degree_pullback_functor"]
def degreePullbackFunctor (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ) :
    AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (ofAlgSpace (X.obj n)).toSchPseudofunctor := by
  let objFun : ∀ W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor,
      AlgebraicSpaceEtaleObject (ofAlgSpace (X.obj n)).toSchPseudofunctor :=
    fun W => ⟨pullbackSpace a ((degreeInclusion Y n).obj W),
      ofPresheafHom ((ObjectProperty.homMk
        (pullback.fst (a.app n).hom
          (((degreeInclusion Y n).obj W).obj.hom).hom) :
        pullbackSpace a ((degreeInclusion Y n).obj W) ⟶ X.obj n).hom),
      (isEtaleSpaceHom_iff _).1
        (algebraicSpacePullbackFst_isEtale a ((degreeInclusion Y n).obj W))⟩
  have hEx : ∀ {W W' : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor}
      (h : W ⟶ W'), ∃! f : objFun W ⟶ objFun W',
        EtaleSiteHom.φ f =
          ((pullbackFunctor a).map ((degreeInclusion Y n).map h)).hom.left := by
    intro W W' h
    refine ((algebraicSpace_etaleSite_comparison (X.obj n)).2 _ _
      (ObjectProperty.homMk
        (pullback.fst (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom) :
        pullbackSpace a ((degreeInclusion Y n).obj W) ⟶ X.obj n)
      (ObjectProperty.homMk
        (pullback.fst (a.app n).hom (((degreeInclusion Y n).obj W').obj.hom).hom) :
        pullbackSpace a ((degreeInclusion Y n).obj W') ⟶ X.obj n) rfl rfl).2 _ ?_
    apply InducedCategory.hom_ext
    change ((pullbackFunctor a).map ((degreeInclusion Y n).map h)).hom.left.hom ≫
        pullback.fst (a.app n).hom (((degreeInclusion Y n).obj W').obj.hom).hom =
      pullback.fst (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom
    have hp2 : (((degreeInclusion Y n).obj W).obj.hom).hom ≫ (Y.map (𝟙 n)).hom =
        (EtaleSiteHom.φ h).hom ≫ (((degreeInclusion Y n).obj W').obj.hom).hom :=
      congrArg InducedCategory.Hom.hom (((degreeInclusion Y n).map h).hom.w).symm
    have hmap : ((pullbackFunctor a).map ((degreeInclusion Y n).map h)).hom.left.hom =
        pullback.map (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom
          (a.app n).hom (((degreeInclusion Y n).obj W').obj.hom).hom
          (X.map (𝟙 n)).hom (EtaleSiteHom.φ h).hom (Y.map (𝟙 n)).hom
          (by simp) hp2 := rfl
    have hw : (pullback.fst (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
          (X.map (𝟙 n)).hom) ≫ (a.app n).hom =
        (pullback.snd (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
          (EtaleSiteHom.φ h).hom) ≫ (((degreeInclusion Y n).obj W').obj.hom).hom := by
      have hp2'' : (((degreeInclusion Y n).obj W).obj.hom).hom ≫ (Y.map (𝟙 n)).hom =
          (((degreeInclusion Y n).obj W).obj.hom).hom := by
        rw [CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      have s1 : (pullback.fst (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
            (X.map (𝟙 n)).hom) ≫ (a.app n).hom =
          pullback.fst (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
            (a.app n).hom := by simp
      have s2 : pullback.fst (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
            (a.app n).hom =
          pullback.snd (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
            (((degreeInclusion Y n).obj W).obj.hom).hom :=
        pullback.condition
      have s3 : pullback.snd (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
            (((degreeInclusion Y n).obj W).obj.hom).hom =
          pullback.snd (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
            ((((degreeInclusion Y n).obj W).obj.hom).hom ≫ (Y.map (𝟙 n)).hom) :=
        congrArg _ hp2''.symm
      have s4 : pullback.snd (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
            ((((degreeInclusion Y n).obj W).obj.hom).hom ≫ (Y.map (𝟙 n)).hom) =
          pullback.snd (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
            ((EtaleSiteHom.φ h).hom ≫ (((degreeInclusion Y n).obj W').obj.hom).hom) :=
        congrArg _ hp2
      have s5 : pullback.snd (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
            ((EtaleSiteHom.φ h).hom ≫ (((degreeInclusion Y n).obj W').obj.hom).hom) =
          (pullback.snd (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
            (EtaleSiteHom.φ h).hom) ≫ (((degreeInclusion Y n).obj W').obj.hom).hom :=
        (Category.assoc _ _ _).symm
      exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
    have key := pullback.lift_fst (f := (a.app n).hom)
      (g := (((degreeInclusion Y n).obj W').obj.hom).hom)
      (h := pullback.fst (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
        (X.map (𝟙 n)).hom)
      (k := pullback.snd (a.app n).hom (((degreeInclusion Y n).obj W).obj.hom).hom ≫
        (EtaleSiteHom.φ h).hom) hw
    rw [hmap]
    exact key.trans (by simp)
  refine ⟨objFun, fun h => Classical.choose (hEx h), ?_, ?_⟩
  · intro W
    have hφid : EtaleSiteHom.φ (𝟙 (objFun W)) =
        ((pullbackFunctor a).map ((degreeInclusion Y n).map (𝟙 W))).hom.left := by
      have hid : ((pullbackFunctor a).map ((degreeInclusion Y n).map (𝟙 W))).hom.left =
          𝟙 (objFun W).V := by
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        rfl
      exact hid.symm
    exact ((Classical.choose_spec (hEx (𝟙 W))).2 (𝟙 _) hφid).symm
  · intro W W' W'' h k
    have hφcomp : EtaleSiteHom.φ (Classical.choose (hEx h) ≫ Classical.choose (hEx k)) =
        ((pullbackFunctor a).map ((degreeInclusion Y n).map (h ≫ k))).hom.left := by
      rw [EtaleSiteHom.comp_φ, (Classical.choose_spec (hEx h)).1,
        (Classical.choose_spec (hEx k)).1]
      simp only [Functor.map_comp]
      rfl
    exact ((Classical.choose_spec (hEx (h ≫ k))).2 _ hφcomp).symm

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
