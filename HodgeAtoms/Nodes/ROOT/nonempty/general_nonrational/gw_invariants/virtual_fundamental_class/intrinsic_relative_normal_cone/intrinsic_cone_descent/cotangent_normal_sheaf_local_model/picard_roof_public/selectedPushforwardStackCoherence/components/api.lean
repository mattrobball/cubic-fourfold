module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.composition_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.identity_modification
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Hom

public noncomputable section

open CategoryTheory Opposite Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u

/-- The fibre functor of the selected pushforward over a slice object is the
slice pushforward. -/
theorem selectedPushforwardStackCoherence_trans_app {C : Type*} [Category* C]
    (J : GrothendieckTopology C) (V : C)
    [∀ W : Over V, HasWeakSheafify ((J.over V).over W) (Type w)]
    [∀ W : Over V, ((J.over V).over W).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf (J.over V) AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (U : Over V) :
    (selectedPushforwardStackCoherence J V d d' φ₀ φ₁ comm).app ⟨op U⟩ =
      (QuotientObject.slicePushforward φ₀ φ₁ comm U).toCatHom :=
  ((@Classical.choose _ _ (QuotientObject.exists_joint_monoidal_assignment
    (J := J.over V))) d d').trans_app φ₀ φ₁ comm U

/-- The slice pushforward is the pushforward of the restricted chain map. -/
theorem slicePushforward_eq_pushforward {C : Type u} [Category.{v} C]
    (K : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (K.over U) (Type w)]
    [∀ U : C, (K.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf K AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (U : C)
    [HasWeakSheafify (K.over U) (Type w)]
    [(K.over U).WEqualsLocallyBijective (Type w)] :
    QuotientObject.slicePushforward φ₀ φ₁ comm U =
      QuotientObject.pushforward (J := K.over U)
        ((K.overPullback AddCommGrpCat.{w} U).map φ₀)
        ((K.overPullback AddCommGrpCat.{w} U).map φ₁)
        (((K.overPullback AddCommGrpCat.{w} U).map_commSq
          (CommSq.mk comm)).w) := rfl

/-- The underlying transformation of the chosen additive quotient pushforward
is the selected pushforward. -/
theorem IsAdditiveQuotientPushforward.toStrongTrans_eq_selectedPushforwardStackCoherence
    {C : Type*} [Category* C]
    (J : GrothendieckTopology C) (V : C)
    [∀ W : Over V, HasWeakSheafify ((J.over V).over W) (Type w)]
    [∀ W : Over V, ((J.over V).over W).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over V) AddCommGrpCat.{w})} {sq : d ⟶ e}
    {g : (PicardStackDiagram.ofArrow (J.over V) d).Hom
      (PicardStackDiagram.ofArrow (J.over V) e)
      (quotientPicardRestriction (J.over V) d) (quotientPicardRestriction (J.over V) e)}
    (hg : IsAdditiveQuotientPushforward (J.over V) sq g) :
    g.toStrongTrans =
      selectedPushforwardStackCoherence J V d.hom e.hom sq.left sq.right sq.w.symm :=
  hg.1
end HodgeAtoms.Stack
