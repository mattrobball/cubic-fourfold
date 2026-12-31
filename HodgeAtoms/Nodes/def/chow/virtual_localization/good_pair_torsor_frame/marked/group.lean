module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.splits_at_good_pairs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked.criterion.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked.point_slice
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_group_label
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public section

open AlgebraicGeometry CategoryTheory
open Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {D : TorusObstructionFixedData k}
local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Fₛ" => (StackOver.ofSlice D.inclusion.stack.val D.inclusion.stack.property.1 D.inclusion.stack.property.2)
attribute [local irreducible]
  stackActionQuotientAtlasMap stackActionQuotientForget
set_option pp.maxSteps 450
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtensionTotalComparison quotientSlice

/-- The labelled quotient comparison on the fixed stack retains the prescribed
torus label under transport to the standard torus and every neutral marking. -/
theorem fixedAtlasGroupLabel
    (T' : Grp (Over Sₖ)) (eG : T' ≅ Tgrp)
    (w : StackActionQuotientLabelledCellWitness Tgrp D.inclusion.stack T' eG
      (groupSchemeActionProjectionPseudofunctor T'.X Fₛ)
      (trivialDmStackGroupAction T' D.inclusion.stack).smul rfl rfl)
    :
    let S := Sₖ
    let T := Tgrp
    let X := D.inclusion.stack
    let A := trivialCoherentAction (yonedaGrp.obj T) X.val
    let M := StackOver.ofSlice D.inclusion.stack.val D.inclusion.stack.property.1 D.inclusion.stack.property.2
    let q := stackActionQuotientForget T X A
    let act := trivialDmStackGroupAction T' D.inclusion.stack
    let proj := groupSchemeActionProjectionPseudofunctor T'.X M
    let atlas := (stackActionQuotientAtlasMap T X A).left
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let m := groupSchemeActionProductChangeGroup eG.inv.hom.hom M
    let a := trivialDmStackGroupAction T X
    let pr := groupSchemeActionProjectionPseudofunctor T.X M
    let hs : m.vcomp proj = pr := groupSchemeActionProductChangeGroup_snd eG.inv.hom.hom M
    let ha : m.vcomp act.smul = a.smul :=
      (congrArg m.vcomp (trivialDmStackGroupAction_smul_eq_proj T' X)).trans
        (hs.trans (trivialDmStackGroupAction_smul_eq_proj T X).symm)
    let c := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso ha.symm) atlas ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) m act.smul atlas ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m w.cell.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) m proj atlas).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso hs) atlas
    ∀ (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (_ : ∀ x, ∃ h, (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj F).map (E.hom.app x) = eqToHom h)
      (β : (atlas ≫ q.left : M.X.toSchPseudofunctor ⟶ sliceExtension F) ≅ M.toBase ≫ n),
      AtlasGroupLabel T M a atlas q.left n E β c := by
  intro S T X A M q act proj atlas F m a pr hs ha c n E hE β
  refine fixedLabelCriterion X eG (Q := (stackActionQuotient T X A).X) atlas hs ha w.cell
    q.left n E hE β ?_
  dsimp only
  intro V z B l hl
  have h := HodgeAtoms.Stack.fixedLabelAtPointSlice X T' eG w V z B l hl
  simp only [Iso.app_inv, Cat.Hom.toNatIso_inv] at h
  exact h
end HodgeAtoms
