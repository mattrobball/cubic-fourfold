module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))


local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F.val)
    (α : A.action ⟶ A.action) (K : F.val ⟶ F.val)

theorem mixedSwap_baseChange_fst {B : Scheme.{0}} {X Z C : StackOver B}
    (q : StackOver.Hom X Z) (c : StackOver.Hom C Z) (u : StackOver.Hom X X)
    (θ : @Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) _ ((u.left : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≫
      (q.left : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)) q.left) :
    let π := TauCeti.Stack.twoFiberProduct.fst.{1,0} q.left c.left
    (StackOver.twoFibreProductBaseChange q q c u θ).left.vcomp π = π.vcomp u.left := by
  intro π
  let σ := TauCeti.Stack.twoFiberProduct.snd.{1,0} q.left c.left
  let δ := (α_ π u.left q.left) ≪≫ Bicategory.whiskerLeftIso π θ ≪≫
    twoFibreProductComm.{0,1} q.left c.left
  have h : (StackOver.twoFibreProductBaseChange q q c u θ).left =
      twoFibreProductLift.{0,1} q.left c.left (π ≫ u.left) σ δ :=
    StackOver.twoFibreProductLiftWithCells_left q c _ (StackOver.twoFibreProductSnd q c) _
  rw [h]
  exact twoFiberProductLift_fst q.left c.left (π ≫ u.left) σ δ

theorem mixedSwap_fst :
    let q := stackActionQuotientForget T F A
    let c := (a.toQuotient q).left
    let r := stackActionMixedQuotientMapAlong T F A a.classifying F A α
    let u := stackActionQuotientMap T F F A A α
    map r.left ⋙ map c = map c ⋙ map u.left := by
  intro q c r u
  have h : ∃ θ, r = StackOver.twoFibreProductBaseChange q q a.classifying u θ := ⟨_, rfl⟩
  obtain ⟨θ, h⟩ := h
  rw [h, ← Pseudofunctor.CoGrothendieck.map_comp_eq, ← Pseudofunctor.CoGrothendieck.map_comp_eq]
  exact congrArg map (mixedSwap_baseChange_fst q a.classifying u θ)

theorem mixedSwap_compare_vertical {C D E H : Type*}
    [Category* C] [Category* D] [Category* E] [Category* H]
    (r : C ⥤ C) (c : C ⥤ D) (u : D ⥤ D) (B : D ⥤ E) (t : E ⥤ E) (P : E ⥤ H)
    (h : r ⋙ c = c ⋙ u) (e : u ⋙ B ≅ B ⋙ t)
    (he : ∀ x, ∃ b, P.map (e.hom.app x) = eqToHom b) :
    ∃ i : r ⋙ c ⋙ B ≅ (c ⋙ B) ⋙ t, ∀ x, ∃ b, P.map (i.hom.app x) = eqToHom b := by
  rw [← Functor.assoc, h]
  exact ⟨Functor.isoWhiskerLeft c e, fun x => he (c.obj x)⟩

theorem mixedSwap_comparison :
    let q := stackActionQuotientForget T F A
    let r := stackActionMixedQuotientMapAlong T F A a.classifying F A α
    let P := stackActionQuotientSlicePresentation T F A
    let W := map (a.toQuotient q).left ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    ∃ i : map r.left ⋙ W ≅ W ⋙ stackActionQuotientTotalMap T α,
      ∀ x, ∃ b, (stackActionQuotientProjection T A).map (i.hom.app x) = eqToHom b := by
  intro q r P W
  obtain ⟨e, he⟩ := exists_quotientMap_comparison T F F A A α
  exact mixedSwap_compare_vertical _ _ _ _ _ _ (mixedSwap_fst a F A α) e he

end HodgeAtoms
