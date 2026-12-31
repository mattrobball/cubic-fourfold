module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_change_of_first_factor_cartesian
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection_base_change
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childD_chartwiseNormalCone.total_fibre_product
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childD_chartwiseNormalCone.subcone_pullback_comparison

/-!
# Chartwise normal-cone condition from chartwise subcone equivalences

This API module for `ChartwiseNormalCone` proves that, taking the normal cone stack to be the
closed subcone itself with the identity map to the ambient, the entire `ChartwiseNormalCone`
predicate reduces to giving, on every relative cone embedding chart `W`, an equivalence of total
categories between `C ×_X U` and `Q_W` commuting with the projection to `Over W.U`.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Bicategory Opposite
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u u' v'

/-- The identity morphism of any stack in groupoids is a closed immersion. -/
theorem isClosedImmersion_id (Z : StackInGroupoids.{u}) :
    IsClosedImmersion (X := Z) (Y := Z) (𝟙 Z.toSchPseudofunctor) := by
  let T : ClosedSubstack Z := ClosedSubstack.top Z
  let idZ : StackInGroupoids.Hom Z Z := 𝟙 Z.toSchPseudofunctor
  have hmem : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : Z.toSchPseudofunctor.obj S),
      T.objects.prop S ((idZ.app S).toFunctor.obj w) := by
    intro S w
    rw [ClosedSubstack.top_objects_prop]
    trivial
  have hFull : ∀ S, (idZ.app S).toFunctor.Full := fun S => by
    change (𝟭 (Z.toSchPseudofunctor.obj S)).Full
    infer_instance
  have hFaith : ∀ S, (idZ.app S).toFunctor.Faithful := fun S => by
    change (𝟭 (Z.toSchPseudofunctor.obj S)).Faithful
    infer_instance
  have hEss : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.toSchPseudofunctor.obj S),
      T.objects.prop S x →
      ∃ w : Z.toSchPseudofunctor.obj S, Nonempty ((idZ.app S).toFunctor.obj w ≅ x) :=
    fun S x _ => ⟨x, ⟨Iso.refl x⟩⟩
  have hl : (T.lift idZ hmem).IsFiberwiseEquiv :=
    closedSubstack_lift_isFiberwiseEquiv T idZ hmem hFull hFaith hEss
  let _ : (T.objects : Z.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    T.isClosedUnderMapObj
  have hcomp : IsClosedImmersion
      (Pseudofunctor.StrongTrans.vcomp (T.lift idZ hmem)
        (Pseudofunctor.ObjectProperty.ι T.objects)) :=
    IsClosedImmersion.precomp_fiberwiseEquiv (T.lift idZ hmem) hl
      (Pseudofunctor.ObjectProperty.ι T.objects) T.isClosedImmersion
  rwa [ClosedSubstack.lift_comp_inclusion T idZ hmem] at hcomp

/-- Given stacks `C, E, G, X, V` with morphisms `i : C ⟶ E`, `q : G ⟶ E`, `π : E ⟶ X`,
`ρ : G ⟶ X`, `u : V ⟶ X` and a 2-isomorphism `θ : q ≫ π ≅ ρ`, together with an equivalence
`e : (C ×_X V).CoGrothendieck ≌ C'` and a functor `F' : C' ⥤ (E ×_X V).CoGrothendieck`
identifying `e.functor ⋙ F'` with `map c`, the total category of `(C ×_E G) ×_X V` is equivalent
to the categorical pullback of `F'` and `map d` compatibly with both projections. -/
theorem exists_total_pullback_equivalence
    {C E G X V : StackInGroupoids.{0}}
    (i : C.toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (q : G.toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (π : E.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ρ : G.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (θ : q ≫ π ≅ ρ)
    (u : V.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {C' : Type u'} [Category.{v'} C']
    (e : (twoFibreProductStack (i.vcomp π) u).toSchPseudofunctor.CoGrothendieck ≌ C')
    (F' : C' ⥤ (twoFibreProductStack π u).toSchPseudofunctor.CoGrothendieck)
    (β : e.functor ⋙ F' ≅
      Pseudofunctor.CoGrothendieck.map
        (twoFibreProductLift π u
          (TauCeti.Stack.twoFiberProduct.fst (i.vcomp π) u ≫ i)
          (TauCeti.Stack.twoFiberProduct.snd (i.vcomp π) u)
          (α_ (TauCeti.Stack.twoFiberProduct.fst (i.vcomp π) u) i π ≪≫
            twoFibreProductComm (i.vcomp π) u))) :
    let toC : C.toSchPseudofunctor ⟶ X.toSchPseudofunctor := i.vcomp π
    let toCone : (twoFibreProductStack i q).toSchPseudofunctor ⟶ C.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} i q
    let toPres : (twoFibreProductStack i q).toSchPseudofunctor ⟶ G.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} i q
    let toG : (twoFibreProductStack i q).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      toPres.vcomp ρ
    let coneToG : toCone ≫ toC ≅ toG :=
      (α_ toCone i π).symm ≪≫
      whiskerRightIso (twoFibreProductComm i q) π ≪≫
      α_ toPres q π ≪≫
      whiskerLeftIso toPres θ
    let ηPres :
        (TauCeti.Stack.twoFiberProduct.fst ρ u ≫ q) ≫ π ≅
          TauCeti.Stack.twoFiberProduct.snd ρ u ≫ u :=
      α_ (TauCeti.Stack.twoFiberProduct.fst ρ u) q π ≪≫
      whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst ρ u) θ ≪≫
      twoFibreProductComm ρ u
    let ηPullToSubcone :
        (TauCeti.Stack.twoFiberProduct.fst toG u ≫ toCone) ≫ toC ≅
          TauCeti.Stack.twoFiberProduct.snd toG u ≫ u :=
      α_ (TauCeti.Stack.twoFiberProduct.fst toG u) toCone toC ≪≫
      whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst toG u) coneToG ≪≫
      twoFibreProductComm toG u
    let ηPullToPres :
        (TauCeti.Stack.twoFiberProduct.fst toG u ≫ toPres) ≫ ρ ≅
          TauCeti.Stack.twoFiberProduct.snd toG u ≫ u :=
      α_ (TauCeti.Stack.twoFiberProduct.fst toG u) toPres ρ ≪≫
      twoFibreProductComm toG u
    let d : (twoFibreProductStack ρ u).toSchPseudofunctor ⟶
        (twoFibreProductStack π u).toSchPseudofunctor :=
      twoFibreProductLift π u
        (TauCeti.Stack.twoFiberProduct.fst ρ u ≫ q)
        (TauCeti.Stack.twoFiberProduct.snd ρ u) ηPres
    let a : (twoFibreProductStack toG u).toSchPseudofunctor ⟶
        (twoFibreProductStack toC u).toSchPseudofunctor :=
      twoFibreProductLift toC u
        (TauCeti.Stack.twoFiberProduct.fst toG u ≫ toCone)
        (TauCeti.Stack.twoFiberProduct.snd toG u) ηPullToSubcone
    let b : (twoFibreProductStack toG u).toSchPseudofunctor ⟶
        (twoFibreProductStack ρ u).toSchPseudofunctor :=
      twoFibreProductLift ρ u
        (TauCeti.Stack.twoFiberProduct.fst toG u ≫ toPres)
        (TauCeti.Stack.twoFiberProduct.snd toG u) ηPullToPres
    ∃ pullEquivalence :
        (twoFibreProductStack toG u).toSchPseudofunctor.CoGrothendieck ≌
          Limits.CategoricalPullback F' (Pseudofunctor.CoGrothendieck.map d),
      Nonempty (pullEquivalence.functor ⋙
          Limits.CategoricalPullback.π₁ F' (Pseudofunctor.CoGrothendieck.map d) ≅
        Pseudofunctor.CoGrothendieck.map a ⋙ e.functor) ∧
      Nonempty (pullEquivalence.functor ⋙
          Limits.CategoricalPullback.π₂ F' (Pseudofunctor.CoGrothendieck.map d) ≅
        Pseudofunctor.CoGrothendieck.map b) := by
  intro toC toCone toPres toG coneToG ηPres ηPullToSubcone ηPullToPres d a b
  let ηSubcone :
      (TauCeti.Stack.twoFiberProduct.fst toC u ≫ i) ≫ π ≅
        TauCeti.Stack.twoFiberProduct.snd toC u ≫ u :=
    α_ (TauCeti.Stack.twoFiberProduct.fst toC u) i π ≪≫
    twoFibreProductComm toC u
  let c : (twoFibreProductStack toC u).toSchPseudofunctor ⟶
      (twoFibreProductStack π u).toSchPseudofunctor :=
    twoFibreProductLift π u
      (TauCeti.Stack.twoFiberProduct.fst toC u ≫ i)
      (TauCeti.Stack.twoFiberProduct.snd toC u) ηSubcone
  obtain ⟨L, hL, ⟨eL₁⟩, ⟨eL₂⟩⟩ := exists_fiberwiseEquiv_pullback_comparison i q π ρ θ u
  have hLeq : (Pseudofunctor.CoGrothendieck.map L).IsEquivalence :=
    coGrothendieckMap_isEquivalence L (fun T =>
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff L).mp hL T.as.unop)
  let eL := (Pseudofunctor.CoGrothendieck.map L).asEquivalence
  have : ∀ U, IsGroupoid ((twoFibreProductStack π u).toSchPseudofunctor.obj U) :=
    fun U => StackInGroupoids.isGroupoid _ U.as.unop
  obtain ⟨γ, hfaith, hfull, hsurj⟩ := coGrothendieck_twoFiberProduct c d
  obtain ⟨E, ⟨hπ₁⟩, ⟨hπ₂⟩⟩ :=
    exists_categoricalPullback_equivalence
      (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst c d))
      (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd c d))
      (Pseudofunctor.CoGrothendieck.map c)
      (Pseudofunctor.CoGrothendieck.map d)
      γ hfaith hfull hsurj e F' β
  refine ⟨eL.trans E, ⟨?_⟩, ⟨?_⟩⟩
  · exact
      Functor.associator (Pseudofunctor.CoGrothendieck.map L) E.functor
        (Limits.CategoricalPullback.π₁ F' (Pseudofunctor.CoGrothendieck.map d)) ≪≫
      Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map L) hπ₁ ≪≫
      (Functor.associator (Pseudofunctor.CoGrothendieck.map L)
        (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst c d))
        e.functor).symm ≪≫
      Functor.isoWhiskerRight
        (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq L
          (TauCeti.Stack.twoFiberProduct.fst c d)).symm ≪≫
          coGrothendieckMapIso eL₁) e.functor
  · exact
      Functor.associator (Pseudofunctor.CoGrothendieck.map L) E.functor
        (Limits.CategoricalPullback.π₂ F' (Pseudofunctor.CoGrothendieck.map d)) ≪≫
      Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map L) hπ₂ ≪≫
      eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq L
        (TauCeti.Stack.twoFiberProduct.snd c d)).symm ≪≫
      coGrothendieckMapIso eL₂

/-- If the quotient map `quotient : G₁ → Ecal` commutes with `proj : G₁ → X` over `X`, and every
relative cone embedding chart `W` admits an equivalence of total categories between `C ×_X U` and
the chosen relative cone chart quotient `Q_W` commuting with the projection to `Over W.U`, then
`ChartwiseNormalCone` holds with the closed subcone itself as the normal cone stack. -/
theorem chartwiseNormalCone_of_subcone_charts {S : Scheme.{0}} {B X : StackOver S}
    (hB : IsAlgebraicStack B.X) (atlas : SmoothAtlas B.X.toSchPseudofunctor)
    (p : StackInGroupoids.Hom X.X B.X) (Ecal : StackOver S)
    (coneData : PresentationCompatibleClosedSubconeStack X Ecal.X) (G₁ : StackOver S)
    (quotient : StackOver.Hom G₁ Ecal) (proj : StackOver.Hom G₁ X)
    (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := G₁.X.toSchPseudofunctor)
      (G := X.X.toSchPseudofunctor)) (quotient.left.vcomp coneData.p) proj.left)
    (hW : ∀ W : RelativeConeEmbeddingChart p,
      let toC := (ClosedSubstack.inclusionOver Ecal coneData.subcone).left.vcomp coneData.p
      let chartProjection : (schemeStack W.U).toSchPseudofunctor.CoGrothendieck ⥤ Over W.U :=
        { obj := fun x => Over.mk (pt (yoneda.obj W.U) x.fiber)
          map := fun f => Over.homMk f.base (hom_eq (yoneda.obj W.U) f.fiber).symm
          map_id := fun _ => Over.OverMorphism.ext rfl
          map_comp := fun _ _ => Over.OverMorphism.ext rfl }
      ∃ e : (twoFibreProductStack toC W.toSource).toSchPseudofunctor.CoGrothendieck ≌
          (chosenRelativeConeChartQuotient hB atlas W).CoGrothendieck,
        Nonempty (e.functor ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
          Pseudofunctor.CoGrothendieck.map
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} toC W.toSource) ⋙ chartProjection)) :
    ChartwiseNormalCone hB atlas p Ecal coneData G₁ quotient proj
      (coneData.subcone.toStackOver Ecal).X
      ((ClosedSubstack.inclusionOver Ecal coneData.subcone).left.vcomp coneData.p)
      (ClosedSubstack.inclusionOver Ecal coneData.subcone).left
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := (coneData.subcone.toStackOver Ecal).X.toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor)) _) := by
  refine ⟨θ, fun W => ?_⟩
  obtain ⟨e, ⟨he⟩⟩ := hW W
  let incl := ClosedSubstack.inclusionOver Ecal coneData.subcone
  let toC : (coneData.subcone.toStackOver Ecal).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    incl.left.vcomp coneData.p
  let toCone := TauCeti.Stack.twoFiberProduct.fst.{1, 0} incl.left quotient.left
  let toPres := TauCeti.Stack.twoFiberProduct.snd.{1, 0} incl.left quotient.left
  let toG := toPres.vcomp proj.left
  let coneToG : toCone ≫ toC ≅ toG :=
    (α_ toCone incl.left coneData.p).symm ≪≫
    whiskerRightIso (twoFibreProductComm incl.left quotient.left) coneData.p ≪≫
    α_ toPres quotient.left coneData.p ≪≫
    whiskerLeftIso toPres θ
  let Q := chosenRelativeConeChartQuotient hB atlas W
  let chartProjection : (schemeStack W.U).toSchPseudofunctor.CoGrothendieck ⥤ Over W.U :=
    { obj := fun x => Over.mk (pt (yoneda.obj W.U) x.fiber)
      map := fun f => Over.homMk f.base (hom_eq (yoneda.obj W.U) f.fiber).symm
      map_id := fun _ => Over.OverMorphism.ext rfl
      map_comp := fun _ _ => Over.OverMorphism.ext rfl }
  let localSubcone := twoFibreProductStack toC W.toSource
  let ηNormal :
      (TauCeti.Stack.twoFiberProduct.fst toC W.toSource ≫ incl.left) ≫ coneData.p ≅
        TauCeti.Stack.twoFiberProduct.snd toC W.toSource ≫ W.toSource :=
    α_ (TauCeti.Stack.twoFiberProduct.fst toC W.toSource) incl.left coneData.p ≪≫
    whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst toC W.toSource)
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := (coneData.subcone.toStackOver Ecal).X.toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor)) toC) ≪≫
    twoFibreProductComm toC W.toSource
  let ηSubcone :
      (TauCeti.Stack.twoFiberProduct.fst toC W.toSource ≫ incl.left) ≫ coneData.p ≅
        TauCeti.Stack.twoFiberProduct.snd toC W.toSource ≫ W.toSource :=
    α_ (TauCeti.Stack.twoFiberProduct.fst toC W.toSource) incl.left coneData.p ≪≫
    twoFibreProductComm toC W.toSource
  have hη : ηNormal = ηSubcone := by
    apply Iso.ext
    change (α_ (TauCeti.Stack.twoFiberProduct.fst toC W.toSource) incl.left coneData.p).hom ≫
        (TauCeti.Stack.twoFiberProduct.fst toC W.toSource ◁ 𝟙 toC ≫
          (twoFibreProductComm toC W.toSource).hom) =
      (α_ (TauCeti.Stack.twoFiberProduct.fst toC W.toSource) incl.left coneData.p).hom ≫
        (twoFibreProductComm toC W.toSource).hom
    congr 1
    exact (congrArg (· ≫ (twoFibreProductComm toC W.toSource).hom)
      (Bicategory.whiskerLeft_id (TauCeti.Stack.twoFiberProduct.fst toC W.toSource) toC)).trans
      (Category.id_comp _)
  let ηPres :
      (TauCeti.Stack.twoFiberProduct.fst proj.left W.toSource ≫ quotient.left) ≫ coneData.p ≅
        TauCeti.Stack.twoFiberProduct.snd proj.left W.toSource ≫ W.toSource :=
    α_ (TauCeti.Stack.twoFiberProduct.fst proj.left W.toSource) quotient.left coneData.p ≪≫
    whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst proj.left W.toSource) θ ≪≫
    twoFibreProductComm proj.left W.toSource
  let ηPullToSubcone :
      (TauCeti.Stack.twoFiberProduct.fst toG W.toSource ≫ toCone) ≫ toC ≅
        TauCeti.Stack.twoFiberProduct.snd toG W.toSource ≫ W.toSource :=
    α_ (TauCeti.Stack.twoFiberProduct.fst toG W.toSource) toCone toC ≪≫
    whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst toG W.toSource) coneToG ≪≫
    twoFibreProductComm toG W.toSource
  let ηPullToPres :
      (TauCeti.Stack.twoFiberProduct.fst toG W.toSource ≫ toPres) ≫ proj.left ≅
        TauCeti.Stack.twoFiberProduct.snd toG W.toSource ≫ W.toSource :=
    α_ (TauCeti.Stack.twoFiberProduct.fst toG W.toSource) toPres proj.left ≪≫
    twoFibreProductComm toG W.toSource
  let cW : StackInGroupoids.Hom localSubcone (twoFibreProductStack coneData.p W.toSource) :=
    twoFibreProductLift coneData.p W.toSource
      (TauCeti.Stack.twoFiberProduct.fst toC W.toSource ≫ incl.left)
      (TauCeti.Stack.twoFiberProduct.snd toC W.toSource) ηSubcone
  let gammaW := twoFibreProductLift coneData.p W.toSource
    (TauCeti.Stack.twoFiberProduct.fst proj.left W.toSource ≫ quotient.left)
    (TauCeti.Stack.twoFiberProduct.snd proj.left W.toSource) ηPres
  let toSubconeW := twoFibreProductLift toC W.toSource
    (TauCeti.Stack.twoFiberProduct.fst toG W.toSource ≫ toCone)
    (TauCeti.Stack.twoFiberProduct.snd toG W.toSource) ηPullToSubcone
  let toPresW := twoFibreProductLift proj.left W.toSource
    (TauCeti.Stack.twoFiberProduct.fst toG W.toSource ≫ toPres)
    (TauCeti.Stack.twoFiberProduct.snd toG W.toSource) ηPullToPres
  let idSub : localSubcone.toSchPseudofunctor ⟶ localSubcone.toSchPseudofunctor :=
    𝟙 localSubcone.toSchPseudofunctor
  let jW := e.inverse ⋙ Pseudofunctor.CoGrothendieck.map idSub
  let qW := e.inverse ⋙ Pseudofunctor.CoGrothendieck.map (idSub.vcomp cW)
  have hjW : jW ≅ e.inverse :=
    Functor.isoWhiskerLeft e.inverse
      (eqToIso (Pseudofunctor.CoGrothendieck.map_id_eq localSubcone.toSchPseudofunctor)) ≪≫
    Functor.rightUnitor e.inverse
  have hmapIdComp : Pseudofunctor.CoGrothendieck.map (idSub.vcomp cW) ≅
      Pseudofunctor.CoGrothendieck.map cW :=
    eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq idSub cW) ≪≫
    Functor.isoWhiskerRight
      (eqToIso (Pseudofunctor.CoGrothendieck.map_id_eq localSubcone.toSchPseudofunctor))
      (Pseudofunctor.CoGrothendieck.map cW) ≪≫
    Functor.leftUnitor (Pseudofunctor.CoGrothendieck.map cW)
  have hqW : qW ≅ e.inverse ⋙ Pseudofunctor.CoGrothendieck.map cW :=
    Functor.isoWhiskerLeft e.inverse hmapIdComp
  have hβ : e.functor ⋙ qW ≅ Pseudofunctor.CoGrothendieck.map cW :=
    Functor.isoWhiskerLeft e.functor hqW ≪≫
    (Functor.associator e.functor e.inverse (Pseudofunctor.CoGrothendieck.map cW)).symm ≪≫
    Functor.isoWhiskerRight e.unitIso.symm (Pseudofunctor.CoGrothendieck.map cW) ≪≫
    Functor.leftUnitor (Pseudofunctor.CoGrothendieck.map cW)
  have hcW_cart :
      @IsTwoCartesian localSubcone (twoFibreProductStack coneData.p W.toSource)
        (coneData.subcone.toStackOver Ecal).X Ecal.X cW
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} toC W.toSource)
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} coneData.p W.toSource) incl.left :=
    twoFibreProduct_changeOfFirstFactor_isTwoCartesian toC coneData.p W.toSource incl.left
      (Iso.refl toC) cW
      (twoFibreProductLift_fstIso coneData.p W.toSource _ _ ηSubcone)
      (twoFibreProductLift_sndIso coneData.p W.toSource _ _ ηSubcone)
      (by
        change (twoFibreProductLift_fstIso coneData.p W.toSource _ _ ηSubcone).hom ▷ coneData.p ≫
            ηNormal.hom = _
        rw [hη]
        exact twoFibreProductLift_comm coneData.p W.toSource _ _ ηSubcone)
  have hcW : IsClosedImmersion (X := localSubcone)
      (Y := twoFibreProductStack coneData.p W.toSource) cW :=
    (isClosedImmersion_iff_isRepresentableWith (X := localSubcone)
      (Y := twoFibreProductStack coneData.p W.toSource) cW).mpr
      (isRepresentableWith_fst_of_isTwoCartesian hcW_cart
        ((isClosedImmersion_iff_isRepresentableWith
          (X := (coneData.subcone.toStackOver Ecal).X) (Y := Ecal.X) incl.left).mp
          coneData.subcone.isClosedImmersion))
  have hidClosed : IsClosedImmersion idSub := isClosedImmersion_id localSubcone
  have hidCompClosed : IsClosedImmersion (idSub.vcomp cW) :=
    IsClosedImmersion.precomp_fiberwiseEquiv idSub
      (StackInGroupoids.Hom.isFiberwiseEquiv_id localSubcone) cW hcW
  have hjProj : jW ⋙ Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.snd toC W.toSource) ⋙ chartProjection ≅
      Pseudofunctor.CoGrothendieck.forget Q :=
    Functor.isoWhiskerRight hjW
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd toC W.toSource) ⋙ chartProjection) ≪≫
    Functor.isoWhiskerLeft e.inverse he.symm ≪≫
    (Functor.associator e.inverse e.functor (Pseudofunctor.CoGrothendieck.forget Q)).symm ≪≫
    Functor.isoWhiskerRight e.counitIso (Pseudofunctor.CoGrothendieck.forget Q) ≪≫
    Functor.leftUnitor (Pseudofunctor.CoGrothendieck.forget Q)
  have hqSnd : qW ⋙ Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource) ≅
      e.inverse ⋙ Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd toC W.toSource) :=
    Functor.isoWhiskerRight hqW
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource)) ≪≫
    Functor.associator e.inverse (Pseudofunctor.CoGrothendieck.map cW)
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource)) ≪≫
    Functor.isoWhiskerLeft e.inverse
      (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq cW
        (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource)).symm ≪≫
        coGrothendieckMapIso (twoFibreProductLift_sndIso coneData.p W.toSource _ _ ηSubcone))
  have hqProj : qW ⋙ Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource) ⋙ chartProjection ≅
      Pseudofunctor.CoGrothendieck.forget Q :=
    (Functor.associator qW
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource))
      chartProjection).symm ≪≫
    Functor.isoWhiskerRight hqSnd chartProjection ≪≫
    Functor.associator e.inverse
      (Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.snd toC W.toSource))
      chartProjection ≪≫
    Functor.isoWhiskerLeft e.inverse he.symm ≪≫
    (Functor.associator e.inverse e.functor (Pseudofunctor.CoGrothendieck.forget Q)).symm ≪≫
    Functor.isoWhiskerRight e.counitIso (Pseudofunctor.CoGrothendieck.forget Q) ≪≫
    Functor.leftUnitor (Pseudofunctor.CoGrothendieck.forget Q)
  obtain ⟨pullEquivalence, hpull₁, hpull₂⟩ :=
    exists_total_pullback_equivalence incl.left quotient.left coneData.p proj.left θ W.toSource
      e qW hβ
  refine ⟨localSubcone, e, idSub, cW, cW, gammaW, toSubconeW, toPresW, e, pullEquivalence,
    hidClosed, hidCompClosed, ⟨hjProj⟩,
    ?_,
    ⟨twoFibreProductLift_fstIso coneData.p W.toSource _ _ ηSubcone,
      twoFibreProductLift_sndIso coneData.p W.toSource _ _ ηSubcone,
      twoFibreProductLift_comm coneData.p W.toSource _ _ ηSubcone⟩,
    ⟨twoFibreProductLift_fstIso coneData.p W.toSource _ _ ηPres,
      twoFibreProductLift_sndIso coneData.p W.toSource _ _ ηPres,
      twoFibreProductLift_comm coneData.p W.toSource _ _ ηPres⟩,
    ⟨twoFibreProductLift_fstIso toC W.toSource _ _ ηPullToSubcone,
      twoFibreProductLift_sndIso toC W.toSource _ _ ηPullToSubcone,
      twoFibreProductLift_comm toC W.toSource _ _ ηPullToSubcone⟩,
    ⟨twoFibreProductLift_fstIso proj.left W.toSource _ _ ηPullToPres,
      twoFibreProductLift_sndIso proj.left W.toSource _ _ ηPullToPres,
      twoFibreProductLift_comm proj.left W.toSource _ _ ηPullToPres⟩,
    ⟨hqProj⟩,
    ⟨hβ.symm⟩,
    ⟨eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq cW
        (TauCeti.Stack.twoFiberProduct.fst coneData.p W.toSource)) ≪≫
      Functor.isoWhiskerRight hβ.symm
        (Pseudofunctor.CoGrothendieck.map
          (TauCeti.Stack.twoFiberProduct.fst coneData.p W.toSource)) ≪≫
      Functor.associator e.functor qW
        (Pseudofunctor.CoGrothendieck.map
          (TauCeti.Stack.twoFiberProduct.fst coneData.p W.toSource))⟩,
    ⟨eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq cW
        (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource)) ≪≫
      Functor.isoWhiskerRight hβ.symm
        (Pseudofunctor.CoGrothendieck.map
          (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource)) ≪≫
      Functor.associator e.functor qW
        (Pseudofunctor.CoGrothendieck.map
          (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource))⟩,
    hpull₁, hpull₂⟩
  refine ⟨twoFibreProductLift_fstIso coneData.p W.toSource _ _ ηSubcone,
    twoFibreProductLift_sndIso coneData.p W.toSource _ _ ηSubcone, ?_⟩
  change (twoFibreProductLift_fstIso coneData.p W.toSource _ _ ηSubcone).hom ▷ coneData.p ≫
      ηNormal.hom = _
  rw [hη]
  exact twoFibreProductLift_comm coneData.p W.toSource _ _ ηSubcone

end HodgeAtoms.Stack
