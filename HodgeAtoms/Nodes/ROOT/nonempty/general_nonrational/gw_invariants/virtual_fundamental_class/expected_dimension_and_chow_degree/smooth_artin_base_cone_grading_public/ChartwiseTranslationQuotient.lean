module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vector_bundle_translation_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import Mathlib.Order.KrullDimension
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotient
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.Topology.Sheaves.Abelian

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TensorProduct Bicategory Order
open Opposite TauCeti.AlgebraicGeometry.Spaces

open scoped Pseudofunctor.StrongTrans Classical Bicategory

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

/-- For an arbitrary base universe, this asks for one representable, étale, surjective atlas
`t : h_T ⟶ X` on which `ℰ` pulls back to the translation quotient `[V(F₁)/V(F₀)]` of finite
locally free sheaves on `T`, and `G₁` pulls back to the scheme stack of `V(F₁)`, with both
equivalences over `T`. -/
@[blueprint "HodgeAtoms.Stack.ChartwiseTranslationQuotient"]
def ChartwiseTranslationQuotient
    {S : Scheme.{u}}
    (X Ecal G₁ : StackOver S)
    (toX : StackOver.Hom Ecal X)
    (proj : StackOver.Hom G₁ X) : Prop :=
  ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X.X),
    IsRepresentableWith (HoldsViaSome @Etale) t ∧
    IsRepresentableWith (HoldsViaSome @Surjective) t ∧
    ∃ (F₀ F₁ : FiniteLocallyFreeSheaf T) (δ : F₀ ⟶ F₁),
      let V₁ := (vectorBundleTranslationAction δ).2.X
      let quotientProjection :
          twoFibreProductStack toX.left t ⟶ schemeStack T :=
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} toX.left t
      let bundleProjection :
          twoFibreProductStack proj.left t ⟶ schemeStack T :=
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} proj.left t
      (∃ e : StackOver.Hom (vectorBundleTranslationQuotient δ) ⟨_, quotientProjection⟩,
        e.left.IsFiberwiseEquiv) ∧
      (∃ e : StackOver.Hom ⟨_, HodgeAtoms.schemeStackMap V₁.hom⟩ ⟨_, bundleProjection⟩,
        e.left.IsFiberwiseEquiv)

/-- The chartwise normal-cone condition relative to an algebraic target stack with a chosen smooth
atlas and a stack `N` over `X` with a morphism to the ambient. On every embedding chart `W`, the
canonical chart quotient `Q_W` constructed from `(hB, atlas)` admits a stack model with a closed
immersion into `N_U` whose composite with the base change `N_U → E_U` is a closed immersion,
identifying `C ×_X U` and `(C ×_E G₁) ×_X U` with `Q_W` and its pullback over `E_U`, commuting
with all projections and 2-fibre-product universal-property coherences. -/
@[blueprint "HodgeAtoms.Stack.ChartwiseNormalCone"]
def ChartwiseNormalCone
    {S : Scheme.{0}}
    {B : StackOver S}
    {X : StackOver S}
    (hB : IsAlgebraicStack B.X)
    (atlas : SmoothAtlas B.X.toSchPseudofunctor)
    (p : StackInGroupoids.Hom X.X B.X)
    (Ecal : StackOver S)
    (coneData : PresentationCompatibleClosedSubconeStack X Ecal.X)
    (G₁ : StackOver S)
    (quotient : StackOver.Hom G₁ Ecal)
    (proj : StackOver.Hom G₁ X)
    (N : StackInGroupoids.{0})
    (projN : StackInGroupoids.Hom N X.X)
    (toAmbient : StackInGroupoids.Hom N Ecal.X)
    (toAmbientOver : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := N.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (toAmbient.vcomp coneData.p) projN) : Prop :=
  let C := coneData.subcone.toStackOver Ecal
  let incl := ClosedSubstack.inclusionOver Ecal coneData.subcone
  let toC : C.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    incl.left.vcomp coneData.p
  let C_G := StackOver.twoFibreProduct incl quotient
  let toCone : C_G.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst incl.left quotient.left
  let toPres : C_G.X.toSchPseudofunctor ⟶ G₁.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd incl.left quotient.left
  let toG : C_G.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    toPres.vcomp proj.left
  let triangle : G₁.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    quotient.left.vcomp coneData.p
  let alongX : G₁.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := proj.left
  let isInduced
      {K F H Y : StackInGroupoids.{0}}
      {f : F.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
      {g : H.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
      (L : K.toSchPseudofunctor ⟶ (twoFibreProductStack f g).toSchPseudofunctor)
      (A : K.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
      (B : K.toSchPseudofunctor ⟶ H.toSchPseudofunctor)
      (η : A ≫ f ≅ B ≫ g) : Prop :=
    ∃ (eA : L ≫ TauCeti.Stack.twoFiberProduct.fst f g ≅ A)
      (eB : L ≫ TauCeti.Stack.twoFiberProduct.snd f g ≅ B),
      eA.hom ▷ f ≫ η.hom =
        (α_ L (TauCeti.Stack.twoFiberProduct.fst f g) f).hom ≫
        L ◁ (twoFibreProductComm f g).hom ≫
        (α_ L (TauCeti.Stack.twoFiberProduct.snd f g) g).inv ≫
        eB.hom ▷ g
  ∃ θ : triangle ≅ alongX,
    let coneToG : toCone ≫ toC ≅ toG :=
      (α_ toCone incl.left coneData.p).symm ≪≫
      whiskerRightIso (twoFibreProductComm incl.left quotient.left) coneData.p ≪≫
      α_ toPres quotient.left coneData.p ≪≫
      whiskerLeftIso toPres θ
    ∀ (W : RelativeConeEmbeddingChart p),
      let Q := chosenRelativeConeChartQuotient hB atlas W
      let chartProjection :
          (schemeStack W.U).toSchPseudofunctor.CoGrothendieck ⥤ Over W.U :=
        { obj := fun x => Over.mk (pt (yoneda.obj W.U) x.fiber)
          map := fun f => Over.homMk f.base (hom_eq (yoneda.obj W.U) f.fiber).symm
          map_id := fun _ => Over.OverMorphism.ext rfl
          map_comp := fun _ _ => Over.OverMorphism.ext rfl }
      let localSubcone := twoFibreProductStack toC W.toSource
      let localAmbient := twoFibreProductStack coneData.p W.toSource
      let localNormal := twoFibreProductStack projN W.toSource
      let localPresentation := twoFibreProductStack proj.left W.toSource
      let localPullback := twoFibreProductStack toG W.toSource
      let ηNormal :
          (TauCeti.Stack.twoFiberProduct.fst projN W.toSource ≫ toAmbient) ≫ coneData.p ≅
            TauCeti.Stack.twoFiberProduct.snd projN W.toSource ≫ W.toSource :=
        α_ (TauCeti.Stack.twoFiberProduct.fst projN W.toSource) toAmbient coneData.p ≪≫
        whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst projN W.toSource) toAmbientOver ≪≫
        twoFibreProductComm projN W.toSource
      let ηSubcone :
          (TauCeti.Stack.twoFiberProduct.fst toC W.toSource ≫ incl.left) ≫ coneData.p ≅
            TauCeti.Stack.twoFiberProduct.snd toC W.toSource ≫ W.toSource :=
        α_ (TauCeti.Stack.twoFiberProduct.fst toC W.toSource) incl.left coneData.p ≪≫
        twoFibreProductComm toC W.toSource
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
      ∃
        (quotientStack : StackInGroupoids.{0})
        (quotientModel : Pseudofunctor.CoGrothendieck
          quotientStack.toSchPseudofunctor ≌ Pseudofunctor.CoGrothendieck Q)
        (quotientInNormal : quotientStack.toSchPseudofunctor ⟶
          localNormal.toSchPseudofunctor)
        (normalInAmbient : localNormal.toSchPseudofunctor ⟶
          localAmbient.toSchPseudofunctor)
        (cW : localSubcone.toSchPseudofunctor ⟶ localAmbient.toSchPseudofunctor)
        (gammaW : localPresentation.toSchPseudofunctor ⟶ localAmbient.toSchPseudofunctor)
        (toSubconeW : localPullback.toSchPseudofunctor ⟶ localSubcone.toSchPseudofunctor)
        (toPresW : localPullback.toSchPseudofunctor ⟶ localPresentation.toSchPseudofunctor)
        (subconeEquivalence : Pseudofunctor.CoGrothendieck localSubcone.toSchPseudofunctor ≌
          Pseudofunctor.CoGrothendieck Q)
        (pullEquivalence : Pseudofunctor.CoGrothendieck localPullback.toSchPseudofunctor ≌
          Limits.CategoricalPullback
            (quotientModel.inverse ⋙
              Pseudofunctor.CoGrothendieck.map
                (quotientInNormal.vcomp normalInAmbient))
            (Pseudofunctor.CoGrothendieck.map gammaW)),
        let jW := quotientModel.inverse ⋙
          Pseudofunctor.CoGrothendieck.map quotientInNormal
        let qW := quotientModel.inverse ⋙
          Pseudofunctor.CoGrothendieck.map (quotientInNormal.vcomp normalInAmbient)
        IsClosedImmersion quotientInNormal ∧
        IsClosedImmersion (quotientInNormal.vcomp normalInAmbient) ∧
        Nonempty (jW ⋙ Pseudofunctor.CoGrothendieck.map
            (TauCeti.Stack.twoFiberProduct.snd projN W.toSource) ⋙
            chartProjection ≅ Pseudofunctor.CoGrothendieck.forget Q) ∧
        isInduced normalInAmbient
          (TauCeti.Stack.twoFiberProduct.fst projN W.toSource ≫ toAmbient)
          (TauCeti.Stack.twoFiberProduct.snd projN W.toSource) ηNormal ∧
        isInduced cW
          (TauCeti.Stack.twoFiberProduct.fst toC W.toSource ≫ incl.left)
          (TauCeti.Stack.twoFiberProduct.snd toC W.toSource) ηSubcone ∧
        isInduced gammaW
          (TauCeti.Stack.twoFiberProduct.fst proj.left W.toSource ≫ quotient.left)
          (TauCeti.Stack.twoFiberProduct.snd proj.left W.toSource) ηPres ∧
        isInduced toSubconeW
          (TauCeti.Stack.twoFiberProduct.fst toG W.toSource ≫ toCone)
          (TauCeti.Stack.twoFiberProduct.snd toG W.toSource) ηPullToSubcone ∧
        isInduced toPresW
          (TauCeti.Stack.twoFiberProduct.fst toG W.toSource ≫ toPres)
          (TauCeti.Stack.twoFiberProduct.snd toG W.toSource) ηPullToPres ∧
        Nonempty (qW ⋙ Pseudofunctor.CoGrothendieck.map
            (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource) ⋙
            chartProjection ≅ Pseudofunctor.CoGrothendieck.forget Q) ∧
        Nonempty (Pseudofunctor.CoGrothendieck.map cW ≅
          subconeEquivalence.functor ⋙ qW) ∧
        Nonempty (Pseudofunctor.CoGrothendieck.map
            (cW.vcomp (TauCeti.Stack.twoFiberProduct.fst coneData.p W.toSource)) ≅
          subconeEquivalence.functor ⋙ qW ⋙
            Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst coneData.p W.toSource)) ∧
        Nonempty (Pseudofunctor.CoGrothendieck.map
            (cW.vcomp (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource)) ≅
          subconeEquivalence.functor ⋙ qW ⋙
            Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd coneData.p W.toSource)) ∧
        Nonempty (pullEquivalence.functor ⋙
            Limits.CategoricalPullback.π₁ qW (Pseudofunctor.CoGrothendieck.map gammaW) ≅
          Pseudofunctor.CoGrothendieck.map toSubconeW ⋙ subconeEquivalence.functor) ∧
        Nonempty (pullEquivalence.functor ⋙
            Limits.CategoricalPullback.π₂ qW (Pseudofunctor.CoGrothendieck.map gammaW) ≅
          Pseudofunctor.CoGrothendieck.map toPresW)






end HodgeAtoms.Stack
