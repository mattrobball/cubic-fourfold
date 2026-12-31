module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.def.chow.equivariant_chow_restriction_exists.centre
import HodgeAtoms.Nodes.def.chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.def.chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.def.qrr_flow.grr.gysin_chart

public import HodgeAtoms.Nodes.def.chow.bivariant_cap
import HodgeAtoms.Nodes.def.chow.bivariant_cap.presentation_square
import HodgeAtoms.Nodes.def.chow.bivariant_cap.comparisons
import HodgeAtoms.Nodes.def.chow.bivariant_cap.chart_push
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.def.chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ

/-- The comparison between two centres over a flat chart, on chosen scheme
presentations, preserves the projections and transports any Gysin equality. -/
@[blueprint "HodgeAtoms.Stack.refinedGysin_scheme_chart_push"]
theorem refinedGysin_scheme_chart_push {Y Y₁ : StackOver S₀}
    {A B Z V D E : Over S₀} [LocallyOfFiniteType D.hom] [LocallyOfFiniteType E.hom]
    (hA : IsSeparatedDMFiniteType (schemeOverStack A)) (hY : IsSeparatedDMFiniteType Y)
    (hB : IsSeparatedDMFiniteType (schemeOverStack B)) (hY₁ : IsSeparatedDMFiniteType Y₁)
    (hZ : IsSeparatedDMFiniteType (schemeOverStack Z)) (hV : IsSeparatedDMFiniteType (schemeOverStack V))
    (i : StackOver.Hom (schemeOverStack A) Y) (i₁ : StackOver.Hom (schemeOverStack B) Y₁)
    (g : StackOver.Hom (schemeOverStack Z) Y) (g₁ : StackOver.Hom (schemeOverStack V) Y₁) (r : ℕ)
    (p : StackOver.Hom (schemeOverStack V) (schemeOverStack Z)) (v : StackOver.Hom Y₁ Y)
    (u : StackOver.Hom (schemeOverStack B) (schemeOverStack A))
    (hv : IsFlatMorphismDMStacks v.left) (sq : IsTwoCartesian u.left i₁.left i.left v.left)
    (hg : g₁.left.vcomp v.left = p.left.vcomp g.left)
    (hi : IsStackRegularClosedImmersionOfCodimension r i.left)
    (hi₁ : IsStackRegularClosedImmersionOfCodimension r i₁.left)
    (hp : IsProperMorphismDMStacks hV hZ p) (hf : IsFlatMorphismDMStacks p.left)
    (hD : IsSeparatedDMFiniteType (schemeOverStack D)) (hE : IsSeparatedDMFiniteType (schemeOverStack E))
    (hT : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hR : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g₁ i₁))
    (d : StackOver.Hom (schemeOverStack D) (StackOver.twoFibreProduct g i))
    (e : StackOver.Hom (schemeOverStack E) (StackOver.twoFibreProduct g₁ i₁))
    (hd : d.left.IsFiberwiseEquiv) (he : e.left.IsFiberwiseEquiv)
    (pd : IsProperMorphismDMStacks hD hT d) (pe : IsProperMorphismDMStacks hE hR e)
    (w : D.left ⟶ Z.left) (z : D.left ⟶ A.left) (w' : E.left ⟶ Z.left) (z' : E.left ⟶ A.left)
    (hw : d.left.vcomp (StackOver.twoFibreProductFst g i).left = schemeStackMap w)
    (hz : d.left.vcomp (StackOver.twoFibreProductSnd g i).left = schemeStackMap z)
    (hw' : (e.left.vcomp (StackOver.twoFibreProductFst g₁ i₁).left).vcomp p.left = schemeStackMap w')
    (hz' : (e.left.vcomp (StackOver.twoFibreProductSnd g₁ i₁).left).vcomp u.left = schemeStackMap z') :
    ∃ (l : E ⟶ D) (_ : IsProper l.left), l.left ≫ w = w' ∧ l.left ≫ z = z' ∧
      ∀ m y (x : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ E.hom (m - (r : ℤ))),
        chowProperPushforward ℂ _ hE hR e pe (schemeRationalChow E _ x) =
          refinedGysin hB hY₁ hV i₁ g₁ r hi₁ m y →
        chowProperPushforward ℂ _ hD hT d pd (schemeRationalChow D (m-r)
          ((Stacks.Chow.properChowPushforward C₀ E.hom D.hom l.left (Over.w l) (m-r)
            (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ x)) =
          refinedGysin hA hY hZ i g r hi m (chowProperPushforward ℂ m hV hZ p hp y) := by
  obtain ⟨q,hsq,hsnd⟩ := exists_cartesian_change_of_centre i i₁ g g₁ p v u sq ⟨eqToIso hg⟩
  have hq := isProperMorphismDMStacks_of_isTwoCartesian hV hZ hR hT hp (isTwoCartesian_swap hsq)
  obtain ⟨l,hl,_⟩ := bivariantPresentationMap e he d hd q
  obtain ⟨pl,hlp⟩ := bivariantPushChart hE hD hR hT pe pd hq l hl
  let eqv : StackOver.Hom (schemeOverStack E) (StackOver.twoFibreProduct g i) :=
    (show (schemeOverStack E).toOver ⟶ (StackOver.twoFibreProduct g i).toOver from e ≫ q)
  refine ⟨l,pl,bivariantPresentationOver (e := eqv) (d := d) l hl _ w' w ?_ hw,
    bivariantPresentationOver (e := eqv) (d := d) l hl _ z' z ?_ hz,?_⟩
  · change (e.left.vcomp q.left).vcomp (StackOver.twoFibreProductFst g i).left = _
    rw [← vcomp_assoc_schemeStack, HodgeAtoms.hom_schemeStack_eq_of_iso hsq.twoCell.some,
      vcomp_assoc_schemeStack, hw']
  · change (e.left.vcomp q.left).vcomp (StackOver.twoFibreProductSnd g i).left = _
    rw [← vcomp_assoc_schemeStack, ← HodgeAtoms.hom_schemeStack_eq_of_iso hsnd.some,
      vcomp_assoc_schemeStack, hz']
  intro m y x hx
  rw [hlp, hx]
  exact DFunLike.congr_fun (refinedGysin_proper_flat_chart hA hY hB hY₁ hZ hV i i₁ g g₁ r p q v u
    hv sq ⟨eqToIso hg⟩ hsq hsnd hi hi₁ hp hf hq m).symm y
end HodgeAtoms.Stack
