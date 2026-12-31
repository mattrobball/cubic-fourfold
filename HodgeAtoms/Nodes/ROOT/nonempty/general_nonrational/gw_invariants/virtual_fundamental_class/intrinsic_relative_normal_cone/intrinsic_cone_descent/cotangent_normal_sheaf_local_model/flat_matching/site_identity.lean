module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.api
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite
universe u

set_option backward.isDefEq.respectTransparency false in
theorem pullbackFunctor_identityIso
    {C : Type} [Category.{0} C] (X : Cᵒᵖ ⥤ AlgSpace.{u}) :
    ∃ e : pullbackFunctor (𝟙 X) ≅ 𝟭 _, ∀ U,
      (e.hom.app U).hom.left.hom =
        pullback.snd ((𝟙 X : X ⟶ X).app U.obj.right).hom U.obj.hom.hom := by
  let p (U : SimplicialSpaceEtaleSite X) : (pullbackFunctor (𝟙 X)).obj U ≅ U := by
    let a : ((𝟙 X : X ⟶ X).app U.obj.right).hom = 𝟙 _ := rfl
    have ha : IsIso ((𝟙 X : X ⟶ X).app U.obj.right).hom := by rw [a]; infer_instance
    apply ObjectProperty.isoMk
    refine Comma.isoMk (ObjectProperty.isoMk _ (asIso
      (pullback.snd ((𝟙 X : X ⟶ X).app U.obj.right).hom U.obj.hom.hom))) (Iso.refl _) ?_
    rw [Iso.refl_hom, X.map_id, Category.comp_id]
    apply ObjectProperty.hom_ext
    change pullback.snd ((𝟙 X : X ⟶ X).app U.obj.right).hom U.obj.hom.hom ≫ U.obj.hom.hom =
      pullback.fst _ _
    exact pullback.condition.symm.trans (Category.comp_id _)
  refine ⟨NatIso.ofComponents p ?_, fun _ => rfl⟩
  intro U V g
  apply ObjectProperty.hom_ext
  apply CommaMorphism.ext
  · apply ObjectProperty.hom_ext
    change ((pullbackFunctor (𝟙 X)).map g).hom.left.hom ≫ pullback.snd ((𝟙 X : X ⟶ X).app V.obj.right).hom V.obj.hom.hom = pullback.snd ((𝟙 X : X ⟶ X).app U.obj.right).hom U.obj.hom.hom ≫ g.hom.left.hom
    simp [pullbackFunctor, pullbackObj]
  · exact (Category.comp_id g.hom.right).trans (Category.id_comp g.hom.right).symm

open CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false in
theorem isIso_identityDiagram_transpose
    {C : Type} [Category.{0} C] (X : Cᵒᵖ ⥤ AlgSpace.{u})
    (ha : (pullbackFunctor (𝟙 X)).IsContinuous (topology X) (topology X) ∧
      RepresentablyFlat (pullbackFunctor (𝟙 X))) :
    let t := ringedToposMorphism (𝟙 X) ha
    IsIso (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv
      (structureSheaf X) (structureSheaf X)) t.structureMap) := by
  let := ha.1
  let := ha.2
  dsimp only
  rw [ringedToposMorphism_structureMap_transpose]
  let a : X ⟶ X := 𝟙 X
  let lift := commRingUniverseLift.{0, u + 1}
  let T := ((pullbackFunctor a).sheafPushforwardContinuous CommRingCat.{u + 1}
    (topology X) (topology X)).obj (structureSheaf X)
  let h : structurePresheaf X ⋙ lift ⟶ T.obj :=
    Functor.whiskerRight (structurePresheafMap a) lift ≫
      Functor.whiskerLeft (pullbackFunctor a).op
        (toSheafify (topology X) (structurePresheaf X ⋙ lift))
  let j := (sheafificationAdjunction (topology X) CommRingCat.{u + 1}).homEquiv
    (structurePresheaf X ⋙ lift) T
  obtain ⟨e, he⟩ := pullbackFunctor_identityIso X
  let i := Functor.sheafPushforwardContinuousId' e CommRingCat.{u + 1} (topology X)
  have hi : j.symm h = i.inv.app (structureSheaf X) := by
    apply j.injective
    rw [Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext U
    change lift.map ((structurePresheafMap a).app U) ≫ _ =
      (toSheafify (topology X) (structurePresheaf X ⋙ lift)).app U ≫
        (structureSheaf X).obj.map (e.hom.app U.unop).op
    have hw : (structurePresheafMap a).app U =
        (structurePresheaf X).map (e.hom.app U.unop).op := by
      rw [structurePresheafMap_app, ← he U.unop]
      rfl
    rw [hw]
    exact (toSheafify (topology X) (structurePresheaf X ⋙ lift)).naturality _
  have : IsIso (j.symm h) := by rw [hi]; infer_instance
  change IsIso (j.symm h ≫ (ringedDirectImageIsoGeneral a (structureSheaf X)).1.hom)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem isIso_identityDiagram_structureMap
    {C : Type} [Category.{0} C] (X : Cᵒᵖ ⥤ AlgSpace.{u})
    (ha : (pullbackFunctor (𝟙 X)).IsContinuous (topology X) (topology X) ∧
      RepresentablyFlat (pullbackFunctor (𝟙 X))) :
    IsIso (ringedToposMorphism (𝟙 X) ha).structureMap := by
  let := ha.1
  let := ha.2
  let t := ringedToposMorphism (𝟙 X) ha
  let adj := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction t.geometric
  obtain ⟨e, _⟩ := pullbackFunctor_identityIso X
  let i := Functor.sheafPushforwardContinuousId' e CommRingCat.{u + 1} (topology X)
  let j := (Sheaf.ringedDirectImage_precomposition
    (pullbackFunctor (𝟙 X)) (geometricMorphism (𝟙 X)) rfl).choose
  have hr : (Sheaf.ringedDirectImage t.geometric).IsEquivalence :=
    Functor.isEquivalence_of_iso (i.symm ≪≫ j)
  have hm : IsIso ((adj.homEquiv _ _) t.structureMap) :=
    isIso_identityDiagram_transpose X ha
  change IsIso t.structureMap
  rw [← (adj.homEquiv _ _).symm_apply_apply t.structureMap, Adjunction.homEquiv_counit]
  infer_instance

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
