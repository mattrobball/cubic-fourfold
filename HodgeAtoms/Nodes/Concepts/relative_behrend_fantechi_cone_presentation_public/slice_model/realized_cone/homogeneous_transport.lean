module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.homogeneous_cone_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hchart.transport_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.action_chart
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.inverse_image_square
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Transport of a homogeneous cone presentation along an equivalence

Let `E` be a stack over `M` with a contracting action and a closed substack which has a homogeneous
cone presentation. Along an equivalence `M ≃ X` of bases and an equivalence `W ≃ E` of total
stacks, compatible with the actions, the inverse image of the substack in `W` has a homogeneous
cone presentation over `X`.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section Bicategory

open Bicategory

variable {B : Type*} [Bicategory B] {P P' E W U : B} {Φ : P' ⟶ P} {Φ' : P ⟶ P'}

/-- A square with equivalences on two opposite sides may be read backwards. -/
private theorem nonempty_iso_of_inverse (c : Φ' ≫ Φ ≅ 𝟙 P) {f : P ⟶ E} {f' : P' ⟶ W}
    {q : W ⟶ E} {k : E ⟶ W} (d : q ≫ k ≅ 𝟙 W) (e : Φ ≫ f ≅ f' ≫ q) :
    Nonempty (Φ' ≫ f' ≅ f ≫ k) :=
  ⟨whiskerLeftIso Φ' ((ρ_ f').symm ≪≫ whiskerLeftIso f' d.symm ≪≫ (α_ f' q k).symm ≪≫
      whiskerRightIso e.symm k) ≪≫ (α_ Φ' (Φ ≫ f) k).symm ≪≫
    whiskerRightIso ((α_ Φ' Φ f).symm ≪≫ whiskerRightIso c f ≪≫ λ_ f) k⟩

/-- A triangle with an equivalence on one side may be read backwards. -/
private theorem nonempty_iso_of_inverse_triangle (c : Φ' ≫ Φ ≅ 𝟙 P) {f : P ⟶ U} {f' : P' ⟶ U}
    (e : Φ ≫ f ≅ f') : Nonempty (Φ' ≫ f' ≅ f) :=
  ⟨whiskerLeftIso Φ' e.symm ≪≫ (α_ Φ' Φ f).symm ≪≫ whiskerRightIso c f ≪≫ λ_ f⟩

/-- Composing with an inverse and then with the morphism gives back the first morphism. -/
private theorem nonempty_iso_comp_cancel (c : Φ' ≫ Φ ≅ 𝟙 P) (a : U ⟶ E) (b : E ⟶ P) :
    Nonempty ((a ≫ b ≫ Φ') ≫ Φ ≅ a ≫ b) :=
  ⟨α_ a (b ≫ Φ') Φ ≪≫ whiskerLeftIso a (α_ b Φ' Φ ≪≫ whiskerLeftIso b c ≪≫ ρ_ b)⟩

/-- A morphism over a base stays over the base after an equivalence of the middle object. -/
private theorem nonempty_iso_over {u : U ⟶ E} {u' : U ⟶ W} {g : W ⟶ E} (θ : u ≅ u' ≫ g)
    {pE : E ⟶ P} {pW : W ⟶ P} (o : g ≫ pE ≅ pW) {s : U ⟶ P} (h : u ≫ pE ≅ s) :
    Nonempty (u' ≫ pW ≅ s) :=
  ⟨whiskerLeftIso u' o.symm ≪≫ (α_ u' g pE).symm ≪≫ whiskerRightIso θ.symm pE ≪≫ h⟩

end Bicategory

/-- A morphism of pseudofunctors which is an equivalence on every fibre is an equivalence. -/
private theorem exists_equivalence_of_isEquivalence {F G : SchPseudofunctor.{u}} (η : F ⟶ G)
    (h : ∀ a, (η.app a).toFunctor.IsEquivalence) :
    ∃ Φ : Bicategory.Equivalence F G, Φ.hom = η :=
  have := h
  ⟨η.equivalenceOfIsEquivalence, η.equivalenceOfIsEquivalence_hom⟩

/-- Let `e` be an equivalence from `M` to `X` over `S`, `E ⟶ M` a stack with a pointed contracting
action and `D` a closed substack of `E` with a homogeneous cone presentation. Let `W ⟶ X` carry a
pointed contracting action with a morphism of actions to `E` over the inverse of `e`, whose map
`W ⟶ E` is isomorphic to an equivalence `w`. Then the inverse image of `D` under `w` has a
homogeneous cone presentation. -/
theorem HasHomogeneousConePresentation.inverseImage_of_equivalence {S : Scheme.{u}}
    {X M : StackOver S} {W E : StackInGroupoids.{u}}
    (e : Bicategory.Equivalence M.X.toSchPseudofunctor X.X.toSchPseudofunctor)
    (overBase : (e.inv ≫ M.toBase : X.X.toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor) ≅ X.toBase)
    {pE : E.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor}
    {A : Cones.PointedContractingA1Action M.X E pE M.toBase} {D : ClosedSubstack E}
    {pW : W.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor}
    {B : Cones.PointedContractingA1Action X.X W pW X.toBase}
    (G : Cones.ActionMorphismOver A e.inv B)
    (w : Bicategory.Equivalence W.toSchPseudofunctor E.toSchPseudofunctor)
    (hw : Nonempty (G.q ≅ w.hom)) (H : HasHomogeneousConePresentation pE A D) :
    HasHomogeneousConePresentation pW B
      (ClosedSubstack.inverseImage (X := W) (Y := E) D w.hom) := by
  obtain ⟨hw⟩ := hw
  have hG : ∀ T, (G.q.app T).toFunctor.IsEquivalence := fun T => by
    have := w.isEquivalence_hom_app T
    exact Functor.isEquivalence_of_iso
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hw.symm T))
  have hg : ∀ T, (e.inv.app T).toFunctor.IsEquivalence := fun T =>
    e.symm.isEquivalence_hom_app T
  obtain ⟨U, v, hét, hsurj, pres, sU, hsU, cone, h, hh, hho, hhc, C, atlas, Jh, J, laws, hatlas,
    hJ, hJ', hsq⟩ := H.homogeneous_ideal_pullback
  have θ : v ≅ (v ≫ e.hom) ≫ e.inv :=
    (Bicategory.rightUnitor v).symm ≪≫ Bicategory.whiskerLeftIso v e.unit ≪≫
      (Bicategory.associator v e.hom e.inv).symm
  obtain ⟨hsU'⟩ := nonempty_iso_over θ overBase hsU
  obtain ⟨R, hRq, hRo⟩ := Cones.exists_actionMorphismOver_of_laws A C laws
  obtain ⟨N, hN, ⟨nf⟩, ⟨ns⟩⟩ := Cones.exists_chart_comparison G hG hg (v ≫ e.hom)
    (HodgeAtoms.schemeStackMap sU) hsU' θ C R hRq hRo
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Bicategory.Equivalence
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} pW (v ≫ e.hom))
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} pE v), Φ.hom = N.φ :=
    exists_equivalence_of_isEquivalence
      (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} pW (v ≫ e.hom))
      (G := TauCeti.Stack.twoFiberProduct.{u + 1, u} pE v) N.φ hN
  have c : Φ.inv ≫ N.φ ≅ 𝟙 _ := Bicategory.whiskerLeftIso Φ.inv (eqToIso hΦ.symm) ≪≫ Φ.counit
  obtain ⟨hfst⟩ := nonempty_iso_of_inverse c
    (Bicategory.whiskerRightIso hw w.inv ≪≫ w.unit.symm) nf
  obtain ⟨hsnd⟩ := nonempty_iso_of_inverse_triangle c ns
  obtain ⟨over⟩ := pres.π_over
  obtain ⟨first⟩ := pres.π_pullback_fst
  obtain ⟨second⟩ := pres.π_pullback_snd
  have liftedFst : (pres.π_pullback ≫ Φ.inv) ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pW (v ≫ e.hom) ≅ pres.π ≫ w.inv :=
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso pres.π_pullback hfst ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso first w.inv
  have liftedSnd := Bicategory.associator pres.π_pullback Φ.inv
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pW (v ≫ e.hom)) ≪≫
    Bicategory.whiskerLeftIso pres.π_pullback hsnd ≪≫ second
  have overNew := Bicategory.whiskerRightIso liftedFst.symm pW ≪≫ Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso (pres.π_pullback ≫ Φ.inv)
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} pW (v ≫ e.hom)) ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso liftedSnd (v ≫ e.hom)
  have full : ∀ T : Scheme.{u},
      (Φ.inv.app (.mk (op T))).toFunctor.Full ∧ (Φ.inv.app (.mk (op T))).toFunctor.Faithful :=
    fun T => by
      have : (Φ.inv.app (.mk (op T))).toFunctor.IsEquivalence :=
        Φ.symm.isEquivalence_hom_app (.mk (op T))
      exact ⟨inferInstance, inferInstance⟩
  obtain ⟨sq⟩ := nonempty_iso_comp_cancel c (HodgeAtoms.schemeStackMap h) pres.π_pullback
  obtain ⟨atlas', -, hatlas', -⟩ := IntrinsicConeDescent.exists_equivariantMorphism_of_square
    atlas N (fun b => by have := hN b; exact ⟨inferInstance, inferInstance⟩)
    (HodgeAtoms.schemeStackMap h ≫ pres.π_pullback ≫ Φ.inv) (sq ≪≫ eqToIso hatlas.symm)
  obtain ⟨⟨eProj, mProj⟩, laws'⟩ := B.existsPullbackFirstProjections (v ≫ e.hom)
    (HodgeAtoms.schemeStackMap sU) hsU'
  refine ⟨⟨U, v ≫ e.hom, (isRepresentableWith_vcomp_equivalence_hom_iff _ e v).mp hét,
    (isRepresentableWith_vcomp_equivalence_hom_iff _ e v).mp hsurj,
    { F₁ := pres.F₁
      isFiniteLocallyFree_F₁ := pres.isFiniteLocallyFree_F₁
      M := pres.M
      isQuasicoherent_M := pres.isQuasicoherent_M
      isFiniteType_M := pres.isFiniteType_M
      B := pres.B
      M_is_degreeOne := pres.M_is_degreeOne
      action := pres.action
      π := pres.π ≫ w.inv
      isSmooth_π := (isRepresentableWith_vcomp_equivalence_hom_iff _ w.symm pres.π).mp
        pres.isSmooth_π
      π_over := ⟨overNew⟩
      isGroupoid_restriction := (twoFibreProductStack pW (v ≫ e.hom)).isGroupoid
      isStack_restriction := (twoFibreProductStack pW (v ≫ e.hom)).isStack
      π_pullback := pres.π_pullback ≫ Φ.inv
      isSmooth_π_pullback :=
        (isRepresentableWith_vcomp_equivalence_hom_iff _ Φ.symm pres.π_pullback).mp
          pres.isSmooth_π_pullback
      isSurjective_π_pullback :=
        (isRepresentableWith_vcomp_equivalence_hom_iff _ Φ.symm pres.π_pullback).mp
          pres.isSurjective_π_pullback
      π_pullback_fst := ⟨liftedFst⟩
      π_pullback_snd := ⟨liftedSnd⟩
      actionGroupoid := ?_ }, sU, hsU', cone, h, hh, hho, hhc,
    B.pullback (v ≫ e.hom) (HodgeAtoms.schemeStackMap sU) hsU', atlas', Jh, J,
    ⟨eProj, mProj, laws'⟩, hatlas', hJ, hJ', ?_⟩⟩
  · let : AddGrpObj ((MorphismProperty.Over.forget _ _ U).obj
        ((totalSpaceScheme U).obj ⟨pres.F₁, pres.isFiniteLocallyFree_F₁⟩)) :=
      addGrpObjTotalSpaceScheme ⟨pres.F₁, pres.isFiniteLocallyFree_F₁⟩
    let := pres.action
    exact isAddActionGroupoidPresentation_of_fullyFaithful Φ.inv full _ pres.actionGroupoid
  · exact exists_isTwoCartesian_inverseImage (pW ≫ X.toBase) w D _ pres.π hsq

end HodgeAtoms.Stack
