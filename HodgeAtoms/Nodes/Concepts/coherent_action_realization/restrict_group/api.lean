module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.compare.api
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
import all TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Restriction of the coherent and strict stable-map actions along a torus homomorphism

The coherent slice postcomposition action of a split torus `T` on the fixed-degree slice
stack of `M_{0,n}(Y, β)`, restricted along a homomorphism `ρ : T' ⟶ T` of split tori via
`CoherentGroupPresheafAction.restrictGroup`, is the coherent action of `T'`, where the action
of `T'` on `Y` is obtained from the action of `T` by the scalar restriction along
`ρ.hom.hom`.

This is the fact needed to identify the descended action on the equivariant stable-map
stack over `T'` with the restriction of the coherent action, as used in
`stable_map_dm_action_realizes_coherent_action`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u r


/-- Check equality after precomposition directly on the original constraints. -/
theorem locallyDiscrete_pseudofunctor_comp_ext {D E : Type*} [Category D] [Category E]
    (J : D ⥤ E) (L : LocallyDiscrete E ⥤ᵖ Cat.{u, u + 1})
    (R : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1})
    (ho : (J.toPseudofunctor.comp L).obj = R.obj)
    (hm : ∀ {a b : LocallyDiscrete D} (f : a ⟶ b), HEq (L.map ⟨J.map f.as⟩) (R.map f))
    (hi : ∀ a : LocallyDiscrete D, HEq (L.mapId ⟨J.obj a.as⟩).hom (R.mapId a).hom)
    (hc : ∀ {a b c : LocallyDiscrete D} (f : a ⟶ b) (g : b ⟶ c),
      HEq (L.mapComp ⟨J.map f.as⟩ ⟨J.map g.as⟩).hom (R.mapComp f g).hom) :
    J.toPseudofunctor.comp L = R := by
  refine locallyDiscrete_pseudofunctor_ext ho (fun f => hm f) (fun a => ?_) (fun f g => ?_)
  · rw [functorToPseudofunctor_comp_mapId_hom]
    exact (CategoryTheory.eqToHom_comp_heq _ _).trans (hi a)
  · rw [functorToPseudofunctor_comp_mapComp_hom]
    exact (CategoryTheory.eqToHom_comp_heq _ _).trans (hc f g)

theorem markedMapActionFullSubcategory_restrictGroup {S : Scheme.{u}} (Y : Over S)
    (G H : (Over S)ᵒᵖ ⥤ GrpCat.{r}) (ρ : H ⟶ G)
    (A : TargetPresheafAction Y.hom G) (B : TargetPresheafAction Y.hom H) (n : ℕ)
    (P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hact : ∀ (U : Over S) (g : H.obj (op U)), (B.act U g).hom = (A.act U (ρ.app (op U) g)).hom) :
    let J := Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
    let L : (markedMapActionPseudofunctor A n).ObjectProperty := ⟨fun a => P.prop ⟨a.as.base⟩⟩
    let R : (markedMapActionPseudofunctor B n).ObjectProperty := ⟨fun a => P.prop ⟨a.as.base⟩⟩
    ∀ [hLclosed : L.IsClosedUnderMapObj] [hRclosed : R.IsClosedUnderMapObj],
      J.toPseudofunctor.comp L.fullsubcategory = R.fullsubcategory := by
  intro J L R hLclosed hRclosed
  have hobj : (J.toPseudofunctor.comp L.fullsubcategory).obj = R.fullsubcategory.obj := by
    funext a
    rfl
  have hmap : ∀ {a b : LocallyDiscrete (Grothendieck (H ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))}
      (f : a ⟶ b), L.fullsubcategory.map ⟨J.map f.as⟩ = R.fullsubcategory.map f := by
    intro a b f
    apply Cat.Hom.ext
    exact objectProperty_lift_eq_of_functor_eq
      (markedMapActPull_of_hom G H ρ A B n hact f.as).symm _ _
  have hHom2 : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ}
      {F₁ F₂ G₁ G₂ : P.fullsubcategory.obj a ⟶ P.fullsubcategory.obj b}
      (hF : F₁ = F₂) (hG : G₁ = G₂) (α : F₁ ⟶ G₁) (β : F₂ ⟶ G₂),
      (∀ X : P.fullsubcategory.obj a,
        HEq (α.toNatTrans.app X).hom.iso.hom.hom.curve
          (β.toNatTrans.app X).hom.iso.hom.hom.curve) → HEq α β := by
    intro a b F₁ F₂ G₁ G₂ hF hG α β h
    subst hF; subst hG
    refine heq_of_eq ?_
    apply Cat.Hom₂.ext
    ext X
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    exact eq_of_heq (h X)
  refine locallyDiscrete_pseudofunctor_comp_ext J L.fullsubcategory R.fullsubcategory hobj (fun f => heq_of_eq (hmap f))
    (fun a => ?_) (fun {a b c} f g => ?_)
  · refine hHom2 (a := ⟨a.as.base⟩) (b := ⟨a.as.base⟩) ((congrArg L.fullsubcategory.map
      (congrArg Quiver.Hom.toLoc (J.map_id a.as))).symm.trans
      (hmap (𝟙 a))) rfl _ _ (fun X => ?_)
    exact HEq.refl (X.obj.of.obj.curve.pullbackIdIso.hom)
  · refine hHom2 (a := ⟨a.as.base⟩) (b := ⟨c.as.base⟩) ((congrArg L.fullsubcategory.map
      (congrArg Quiver.Hom.toLoc (J.map_comp f.as g.as))).symm.trans
      (hmap (f ≫ g))) (congrArg₂ (· ≫ ·) (hmap f) (hmap g)) _ _ (fun X => ?_)
    exact HEq.refl ((X.obj.of.obj.curve.pullbackCompIso f.as.base.unop.left g.as.base.unop.left).inv)

/-- Restricting the coherent split-torus action on the fixed-degree slice along a homomorphism
`ρ : T' ⟶ T` of split tori gives the coherent action of `T'`, where `T'` acts on `Y` through the
scalar restriction along `ρ.hom.hom`. -/
theorem degreeStableMapCoherentAction_restrictGroup
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (T' : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT' : IsSplitTorusOver T') [ModObj T'.X Y.over]
    (ρ : T' ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    letI := degreeStableMapProperty_isClosed Y n β
    (degreeStableMapCoherentAction Y T hT n β).restrictGroup (yonedaGrp.map ρ) =
      degreeStableMapCoherentAction Y T' hT' n β := by
  let : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  let := degreeStableMapProperty_isClosed Y n β
  have hext : ∀ x y : CoherentGroupPresheafAction (yonedaGrp.obj T')
      (degreeStableMapProperty Y n β).fullsubcategory, x.action = y.action → x = y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ (h : x = y)
    subst h
    rfl
  apply hext
  exact markedMapActionFullSubcategory_restrictGroup Y.over (yonedaGrp.obj T) (yonedaGrp.obj T')
    (yonedaGrp.map ρ) (TargetPresheafAction.ofModObj T Y.over) (TargetPresheafAction.ofModObj T' Y.over)
    n (degreeStableMapProperty Y n β)
    (fun U g => TargetPresheafAction.ofModObj_act_scalarRestriction_hom T T' ρ Y.over U g)
    (hLclosed := degreeStableMapProperty_markedActionPact_closed Y T hT n β)
    (hRclosed := degreeStableMapProperty_markedActionPact_closed Y T' hT' n β)

theorem degreeStableMapStrictSliceAction_eq (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hP : ∀ (U : Over (Spec (.of ℂ))) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.over.hom U.hom n), (degreeStableMapProperty Y n β).prop ⟨op U⟩ X →
        (degreeStableMapProperty Y n β).prop ⟨op U⟩
          ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y.over) n U g).obj X)) :
    letI := degreeStableMapProperty_isClosed Y n β
    degreeStableMapStrictSliceAction Y T hT n β =
      restrictMarkedMapStrictSliceAction T Y.over (TargetPresheafAction.ofModObj T Y.over) n
        (degreeStableMapProperty Y n β) hP := by
  exact Eq.trans (Eq.refl _) (Eq.refl _)

end HodgeAtoms
