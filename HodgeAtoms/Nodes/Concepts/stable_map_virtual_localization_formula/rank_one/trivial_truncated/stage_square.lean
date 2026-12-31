module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.chowDimension
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.inverse
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.cartesian_cell

/-!
# The mixed stage of a stack with trivial action over the base stage
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj DirectSum BigOperators

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

/-- A square over a scheme stays 2-Cartesian when its left corner is replaced by a stack which maps to
it by an equivalence. -/
private theorem square_of_corner_equiv {S : Scheme.{0}} {A B B' C : StackInGroupoids.{0}}
    {top : StackInGroupoids.Hom A B'} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B' (schemeStack S)} {bot : StackInGroupoids.Hom C (schemeStack S)}
    (h : IsTwoCartesian left top bot right)
    (m : StackInGroupoids.Hom A B) (w : StackInGroupoids.Hom B B')
    (hw : w.IsFiberwiseEquiv)
    (right' : StackInGroupoids.Hom B (schemeStack S)) (hr : w.vcomp right = right')
    (θ : @Iso (A.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (m.vcomp w) top)
    (hc : m.vcomp right' = left.vcomp bot) :
    IsTwoCartesian left m bot right' := by
  let one : StackInGroupoids.Hom (schemeStack S) (schemeStack S) :=
    Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
  have hR : IsTwoCartesian w right' right one := by
    subst hr
    refine isTwoCartesian_of_isFiberwiseEquiv hw (StackInGroupoids.Hom.isFiberwiseEquiv_id _)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (w.vcomp right)).inv.as ?_
    intro U
    rw [← Pseudofunctor.StrongTrans.isoApp_inv]
    infer_instance
  have hO : IsTwoCartesian (m.vcomp w) left right (bot.vcomp one) :=
    isTwoCartesian_of_iso_top_bot θ.symm
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) bot).symm (isTwoCartesian_swap h)
  exact isTwoCartesian_swap (isTwoCartesian_paste_cancel_scheme S rfl rfl hR hO (eqToIso hc))

/-- The second projection of the fibre product with a map that is the identity is an equivalence. -/
private theorem snd_isFiberwiseEquiv_of_heq_id {S : Scheme.{0}} {A B C : StackOver S}
    (f : StackOver.Hom A B) (hA : A = B) (hf : HEq f (𝟙 (StackOver.toOver B)))
    (c : StackOver.Hom C B) :
    StackInGroupoids.Hom.IsFiberwiseEquiv (StackOver.twoFibreProductSnd f c).left := by
  subst hA
  cases eq_of_heq hf
  exact StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_snd_id c.left

/-- The mixed stage of the absolute base action is equivalent to the quotient of the good pair. -/
theorem absoluteMixedStageSnd_isFiberwiseEquiv {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver (Grp.X Tor(k, r))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v d) :
    StackInGroupoids.Hom.IsFiberwiseEquiv
      (StackOver.twoFibreProductSnd (absoluteEdidinGrahamMixedSpaces q).baseAction
        a.classifying).left :=
  snd_isFiberwiseEquiv_of_heq_id _ (absoluteEdidinGrahamMixedSpaces_base (q := q))
    (absoluteEdidinGrahamMixedSpaces_baseAction_heq (q := q)) _

open TauCeti.AlgebraicGeometry.Spaces in
/-- The mixed projection to a component with trivial action is 2-Cartesian over the base,
with the stage square transported to the induced-diagram stage. -/
theorem trivialStageSquare {k : Type} [Field k] {r : ℕ} (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tor(k, r)) F F
      (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val) (𝟙 _) desc)
    {v : ℤ} (a : EdidinGrahamStablePair (K := k) r v (OnBase F).chowDimension) :
    ∃ (e : ((trivialActionMixedProjection r F hdesc a).left ≫ (OnBase F).toBase :
        (a.mixed (stackActionQuotientForget Tor(k, r) F
          (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val))).X.toSchPseudofunctor ⟶
          (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅
        (((absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget Tor(k, r) F
          (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val))).inducedDiagram v
            (OnBase F).chowDimension).stage a).left ≫
          (a.mixed (absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget Tor(k, r) F
            (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val))).baseAction).toBase)
      (sq : TwoCartesianSquare (OnBase F).toBase
        (a.mixed (absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget Tor(k, r) F
          (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val))).baseAction).toBase),
      sq.apex = (a.mixed (stackActionQuotientForget Tor(k, r) F
          (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val))).X.toSchPseudofunctor ∧
      HEq sq.fst (trivialActionMixedProjection r F hdesc a).left ∧
      HEq sq.snd (((absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget Tor(k, r) F
          (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val))).inducedDiagram v
            (OnBase F).chowDimension).stage a).left ∧ HEq sq.comm e := by
  let q := stackActionQuotientForget Tor(k, r) F
    (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val)
  let D := absoluteEdidinGrahamMixedSpaces q
  let δ := D.inducedDiagram v (OnBase F).chowDimension
  exact exists_cell_of_isTwoCartesian (square_of_corner_equiv
    (trivialActionMixedStageProjection r F hF hdesc a).1 (δ.stage a).left
    (StackOver.twoFibreProductSnd D.baseAction a.classifying).left
    (absoluteMixedStageSnd_isFiberwiseEquiv q a)
    (a.mixed D.baseAction).toBase
    (Over.w (StackOver.twoFibreProductSnd D.baseAction a.classifying))
    (δ.stageTorsor a).symm
    ((Over.w (δ.stage a)).trans
      (Over.w (trivialActionMixedProjection r F hdesc a)).symm))

end HodgeAtoms
