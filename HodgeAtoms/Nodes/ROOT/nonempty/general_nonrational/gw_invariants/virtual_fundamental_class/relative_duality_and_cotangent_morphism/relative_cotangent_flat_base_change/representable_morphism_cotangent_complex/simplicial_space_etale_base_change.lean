module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structurePresheaf
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u v w

variable {C : Type v} [Category.{w} C]
  {X Y : Cᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)

/-- The algebraic space underlying the levelwise base change of an étale object
over a semisimplicial algebraic space. Its value is the presheaf pullback, with
algebraicity supplied by `isAlgebraicSpace_pullback`. -/
abbrev pullbackSpace (U : SimplicialSpaceEtaleSite Y) : AlgSpace.{u} :=
  ⟨pullback (a.app U.obj.right).hom U.obj.hom.hom,
    isAlgebraicSpace_pullback _ _ (X.obj U.obj.right).property
      U.obj.left.property (Y.obj U.obj.right).property⟩

/-- Étale morphisms of algebraic spaces are stable under base change.
Here the fibre product is computed in presheaves on schemes. -/
@[blueprint "simplicial_space_etale_base_change"]
theorem algebraicSpacePullbackFst_isEtale (U : SimplicialSpaceEtaleSite Y) :
    IsEtaleSpaceHom (ObjectProperty.homMk
      (CategoryTheory.Limits.pullback.fst (a.app U.obj.right).hom U.obj.hom.hom) :
        pullbackSpace a U ⟶ X.obj U.obj.right) := by
  obtain ⟨_, _, hU⟩ := (isEtaleSpaceHom_iff _).1 U.property
  rw [isEtaleSpaceHom_iff]
  refine ⟨fun T => isGroupoid _ T, fun T => isGroupoid _ T, ?_⟩
  intro T t
  let k := homOfStrongTrans t
  have hPB := IsPullback.of_hasPullback (a.app U.obj.right).hom U.obj.hom.hom
  let tY : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace (Y.obj U.obj.right)) :=
    HodgeAtoms.Stack.ofPresheafHom (k ≫ (a.app U.obj.right).hom)
  obtain ⟨R, hR⟩ := hU T tY
  obtain ⟨r, hr⟩ := R.exists_isPullback
  change IsPullback r R.toBase U.obj.hom.hom (k ≫ (a.app U.obj.right).hom) at hr
  let l := hPB.lift (R.toBase ≫ k) r hr.w.symm
  have hSnd : l ≫ (pullback.snd (a.app U.obj.right).hom U.obj.hom.hom) = r := hPB.lift_snd _ _ _
  have hLeft : IsPullback l R.toBase
      (CategoryTheory.Limits.pullback.fst (a.app U.obj.right).hom U.obj.hom.hom) k := by
    apply IsPullback.of_right (h₁₂ := (pullback.snd (a.app U.obj.right).hom U.obj.hom.hom))
      (v₁₃ := U.obj.hom.hom) (h₂₂ := (a.app U.obj.right).hom)
    · rw [hSnd]
      exact hr
    · exact hPB.lift_fst _ _ _
    · exact hPB.flip
  let m : StackInGroupoids.Hom
      (ofAlgSpace (pullbackSpace a U)) (ofAlgSpace (X.obj U.obj.right)) :=
    HodgeAtoms.Stack.ofPresheafHom
      (CategoryTheory.Limits.pullback.fst (a.app U.obj.right).hom U.obj.hom.hom)
  obtain ⟨R', e, he⟩ := exists_spaceRep_toBase_eq
    (m := m) (t := t) R.isAlgebraicSpace hLeft
  refine ⟨R', ?_⟩
  have transfer {P Q : SchemePresheaf.{u}} (e : P = Q) (q : Q ⟶ yoneda.obj T) :
      HoldsViaSome @Etale (eqToHom e ≫ q) ↔ HoldsViaSome @Etale q := by
    subst Q
    simp
  rw [he]
  exact (transfer e _).mpr hR

/-- Base change of étale objects, level by level. -/
def pullbackObj (U : SimplicialSpaceEtaleSite Y) : SimplicialSpaceEtaleSite X :=
  ⟨⟨pullbackSpace a U, U.obj.right,
    (ObjectProperty.homMk (CategoryTheory.Limits.pullback.fst
      (a.app U.obj.right).hom U.obj.hom.hom) : pullbackSpace a U ⟶ X.obj U.obj.right)⟩,
    algebraicSpacePullbackFst_isEtale a U⟩

/-- Base change on the total small étale sites of a simplicial map. -/
def pullbackFunctor : SimplicialSpaceEtaleSite Y ⥤ SimplicialSpaceEtaleSite X where
  obj := pullbackObj a
  map {U V} b := ObjectProperty.homMk {
    left := ObjectProperty.homMk <| pullback.map
      (a.app U.obj.right).hom U.obj.hom.hom
      (a.app V.obj.right).hom V.obj.hom.hom
      (X.map b.hom.right).hom b.hom.left.hom (Y.map b.hom.right).hom
      (by
        have h := congrArg (fun f => InducedCategory.Hom.hom f)
          (a.naturality b.hom.right)
        change (X.map b.hom.right).hom ≫ (a.app V.obj.right).hom =
          (a.app U.obj.right).hom ≫ (Y.map b.hom.right).hom at h
        exact h.symm)
      (by
        have h := congrArg (fun f => InducedCategory.Hom.hom f) b.hom.w
        change b.hom.left.hom ≫ V.obj.hom.hom =
          U.obj.hom.hom ≫ (Y.map b.hom.right).hom at h
        exact h.symm)
    right := b.hom.right
    w := by
      apply ObjectProperty.hom_ext
      change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
      exact pullback.lift_fst _ _ _
  }
  map_id U := by
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · apply ObjectProperty.hom_ext
      apply pullback.hom_ext <;>
        simp [pullbackObj, pullback.map]
    · rfl
  map_comp b c := by
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · apply ObjectProperty.hom_ext
      apply pullback.hom_ext <;>
        simp [pullbackObj, pullback.map, Functor.map_comp,
          Category.assoc]
    · rfl

/-- Pull back a function on an étale object along the projection from its base change,
using the levelwise pullback functor on total étale sites. -/
@[no_expose]
def structurePresheafMap :
    structurePresheaf Y ⟶ (pullbackFunctor a).op ⋙ structurePresheaf X where
  app U := CommRingCat.ofHom (globalFunctionsMap (pullback.snd (a.app U.unop.obj.right).hom U.unop.obj.hom.hom))
  naturality U V f := by
    have h :
        ((pullbackFunctor a).map f.unop).hom.left.hom ≫ (pullback.snd (a.app U.unop.obj.right).hom U.unop.obj.hom.hom) =
          (pullback.snd (a.app V.unop.obj.right).hom V.unop.obj.hom.hom) ≫ (source.map f.unop).hom :=
      pullback.lift_snd _ _ _
    apply CommRingCat.hom_ext
    exact (globalFunctionsMap_comp _ _).trans
      ((congrArg globalFunctionsMap h.symm).trans (globalFunctionsMap_comp _ _).symm)


/-- Successive base changes of an object on the total site compare with the
single base change along the composite, via the pullback pasting isomorphism. -/
def pullbackCompIsoApp {Z : Cᵒᵖ ⥤ AlgSpace.{u}} (b : Z ⟶ X)
    (U : SimplicialSpaceEtaleSite Y) :
    pullbackObj b (pullbackObj a U) ≅ pullbackObj (b ≫ a) U := by
  let f := (a.app U.obj.right).hom
  let g := U.obj.hom.hom
  let k := (b.app U.obj.right).hom
  let e := pullbackRightPullbackFstIso f g k
  apply ObjectProperty.isoMk
  refine Comma.isoMk (ObjectProperty.isoMk _ e) (Iso.refl _) ?_
  calc
    _ = (pullbackObj b (pullbackObj a U)).obj.hom := by
      apply ObjectProperty.hom_ext
      exact pullbackRightPullbackFstIso_hom_fst f g k
    _ = _ := by
      let z := (pullbackObj b (pullbackObj a U)).obj
      exact (Category.comp_id z.hom).symm.trans
        (congrArg (fun k => z.hom ≫ k) (Z.map_id z.right).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pasting of the levelwise fibre products is natural on the total étale sites. -/
@[no_expose]
def pullbackFunctorCompIso
    {Z : Cᵒᵖ ⥤ AlgSpace.{u}} (b : Z ⟶ X) :
    pullbackFunctor a ⋙ pullbackFunctor b ≅ pullbackFunctor (b ≫ a) :=
  NatIso.ofComponents (pullbackCompIsoApp a b) (by
    intro U V s
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · apply ObjectProperty.hom_ext
      apply pullback.hom_ext
      · change ((pullbackFunctor b).map ((pullbackFunctor a).map s)).hom.left.hom ≫
            (pullbackRightPullbackFstIso (a.app V.obj.right).hom V.obj.hom.hom
              (b.app V.obj.right).hom).hom ≫
            CategoryTheory.Limits.pullback.fst ((b ≫ a).app V.obj.right).hom V.obj.hom.hom =
            (pullbackRightPullbackFstIso (a.app U.obj.right).hom U.obj.hom.hom
            (b.app U.obj.right).hom).hom ≫ ((pullbackFunctor (b ≫ a)).map s).hom.left.hom ≫
              CategoryTheory.Limits.pullback.fst ((b ≫ a).app V.obj.right).hom V.obj.hom.hom
        simp [pullbackFunctor, pullbackObj, Category.assoc]
      · change ((pullbackFunctor b).map ((pullbackFunctor a).map s)).hom.left.hom ≫
            (pullbackRightPullbackFstIso (a.app V.obj.right).hom V.obj.hom.hom
              (b.app V.obj.right).hom).hom ≫ (pullback.snd ((b ≫ a).app V.obj.right).hom V.obj.hom.hom) =
            (pullbackRightPullbackFstIso (a.app U.obj.right).hom U.obj.hom.hom
            (b.app U.obj.right).hom).hom ≫ ((pullbackFunctor (b ≫ a)).map s).hom.left.hom ≫
              (pullback.snd ((b ≫ a).app V.obj.right).hom V.obj.hom.hom)
        simp [pullbackFunctor, pullbackObj, Category.assoc]
    · exact (Category.comp_id s.hom.right).trans (Category.id_comp s.hom.right).symm)

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
