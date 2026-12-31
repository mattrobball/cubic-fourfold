module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_properties
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_vector_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_lift_equiv
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_cell
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_lift_equiv
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.two_fiber_over_equiv
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_assembly
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section EdidinGrahamBundleAssembly

/-- The 2-categorical core of `eg_triple_Pac_equiv_YΩ`: for `M = Q ×_BT B_a` and
`f₁ : Y ⟶ M`, the 2-fibre product `Y ×_M (M ×_Q (Q ×_BT B_b))` is equivalent over `Y` to
`Y ×_(B_a) Ω`, when `B_b ≃ U_b` over `BT`, the classifying maps of `B_a` agree, and
`Ω ≃ U_b ×_BT B_a` over `B_a`. -/
private theorem egTriplePacChain {Y Q BT Ba Bb Ub Ω : SchPseudofunctor.{u}}
    (qq : Q ⟶ BT) (acls cBa : Ba ⟶ BT) (bcls : Bb ⟶ BT) (fgt : Ub ⟶ BT)
    (f1 : Y ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} qq acls)
    (e : Bb ⟶ Ub) (he : ∀ X, (e.app X).toFunctor.IsEquivalence) (ce : e ≫ fgt ≅ bcls)
    (hBa : acls ≅ cBa) (πΩ : Ω ⟶ Ba)
    (tU : Ω ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} fgt cBa)
    (htU : ∀ X, (tU.app X).toFunctor.IsEquivalence)
    (ctU : tU ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fgt cBa ≅ πΩ) :
    ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} f1
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qq acls)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qq bcls)) ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} (f1 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qq acls) πΩ,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f1 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qq acls) πΩ ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f1
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qq acls)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qq bcls))) := by
  let ga := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qq acls
  let ψ := f1 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qq acls
  have h1 := twoFiber_paste_overEquiv f1 ga (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qq bcls)
  have h2 := twoFiber_paste_overEquiv (f1 ≫ ga) qq bcls
  have h3 := twoFiber_rightLeg_overEquiv ((f1 ≫ ga) ≫ qq) bcls fgt e ce he
  let φ : (f1 ≫ ga) ≫ qq ≅ ψ ≫ cBa :=
    α_ f1 ga qq ≪≫ Bicategory.whiskerLeftIso f1 (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qq acls) ≪≫
      (α_ f1 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qq acls) acls).symm ≪≫ Bicategory.whiskerLeftIso ψ hBa
  obtain ⟨L4, hL4, cL4, -⟩ := twoFiber_leftIso_overEquiv φ fgt
  have h4 : ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} ((f1 ≫ ga) ≫ qq) fgt ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} (ψ ≫ cBa) fgt,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (ψ ≫ cBa) fgt ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ((f1 ≫ ga) ≫ qq) fgt) := ⟨L4, hL4, cL4⟩
  have h5 := twoFiber_rightLeg_overEquiv ψ πΩ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fgt cBa) tU ctU htU
  have h6 := twoFiber_rightLeg_overEquiv ψ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fgt cBa)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} cBa fgt) (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} fgt cBa)
    (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} fgt cBa)
    (fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} fgt cBa X)
  have h7 := twoFiber_paste_overEquiv ψ cBa fgt
  exact overEquiv_trans h1 (overEquiv_trans h2 (overEquiv_trans h3 (overEquiv_trans h4
    (overEquiv_symm (overEquiv_trans h5 (overEquiv_trans h6 h7))))))

/-- Fibrewise equivalence `P_ac = Y ×_{M_a} (a.common b q) ≃ Y ×_{B_a} Ω_ab` over `Y`. -/
lemma eg_triple_Pac_equiv_YΩ
    {K : Type u} [Field K] (t : ℕ)
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X.val)
    (v d : ℤ)
    (a b c : EdidinGrahamStablePair (K := K) t v d)
    {Ω_ab : Scheme.{u}} (π_Ω : Ω_ab ⟶ a.pair.quotient.left)
    (X_Ub : FppfSliceStack (Spec (CommRingCat.of K)))
    (A_Ub : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X_Ub.val)
    (c_Ba : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom)))
        (quotientStackOver (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))).X
          (Over.mk (𝟙 (Spec (CommRingCat.of K))))))
    (e_Ub : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map b.pair.quotient.hom)))
        (stackActionQuotient (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X_Ub A_Ub))
    (he_Ub_equiv : e_Ub.left.IsFiberwiseEquiv)
    (he_Ub_cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map b.pair.quotient.hom))).X.toSchPseudofunctor)
        (G := (quotientStackOver (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))).X
          (Over.mk (𝟙 (Spec (CommRingCat.of K))))).X.toSchPseudofunctor))
      (e_Ub.left.vcomp (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X_Ub A_Ub).left)
      b.classifying.left)
    (hBa_cls : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor)
        (G := (quotientStackOver (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))).X
          (Over.mk (𝟙 (Spec (CommRingCat.of K))))).X.toSchPseudofunctor))
      a.classifying.left c_Ba.left)
    (t_U0 : (schemeStack Ω_ab).toSchPseudofunctor ⟶
      (StackOver.twoFibreProduct
        (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X_Ub A_Ub)
        c_Ba).X.toSchPseudofunctor)
    (ht_U0_equiv : StackInGroupoids.Hom.IsFiberwiseEquiv t_U0)
    (ht_U0_Ba : t_U0 ≫
      (StackOver.twoFibreProductSnd
        (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X_Ub A_Ub)
        c_Ba).left ≅ schemeStackMap π_Ω) :
    let Tgrp := TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
    let q := stackActionQuotientForget Tgrp X A
    let Y := a.common c q
    let ψ_Ba : StackOver.Hom Y (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))) :=
      Over.homMk ((a.commonFst c q).left ≫ (StackOver.twoFibreProductSnd q a.classifying).left)
        ((Category.assoc _ _ _).trans
          ((congrArg ((a.commonFst c q).left ≫ ·)
            (Over.w (StackOver.twoFibreProductSnd q a.classifying))).trans
            (Over.w (a.commonFst c q))))
    let hΩ_to_Ba : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (π_Ω ≫ a.pair.quotient.hom))))
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))) :=
      StackOver.Hom.mk' (schemeStackMap π_Ω) (fun T x => by
        change (pt (yoneda.obj Ω_ab) x ≫ π_Ω) ≫ a.pair.quotient.hom =
          pt (yoneda.obj Ω_ab) x ≫ (π_Ω ≫ a.pair.quotient.hom)
        rw [Category.assoc])
    let P_ac := StackOver.twoFibreProduct (a.commonFst c q) (a.commonFst b q)
    ∃ Pac_to_YΩ : StackOver.Hom P_ac (StackOver.twoFibreProduct ψ_Ba hΩ_to_Ba),
      Pac_to_YΩ.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P_ac.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
        (Pac_to_YΩ.left.vcomp (StackOver.twoFibreProductFst ψ_Ba hΩ_to_Ba).left)
        (StackOver.twoFibreProductFst (a.commonFst c q) (a.commonFst b q)).left) := by
  intro Tgrp q Y ψ_Ba hΩ_to_Ba P_ac
  obtain ⟨F, hF, ⟨cF⟩⟩ := egTriplePacChain q.left a.classifying.left c_Ba.left
    b.classifying.left (stackActionQuotientForget Tgrp X_Ub A_Ub).left
    (a.commonFst c q).left e_Ub.left
    (fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff e_Ub.left).mp he_Ub_equiv T)
    he_Ub_cell hBa_cls (schemeStackMap π_Ω) t_U0
    (fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff t_U0).mp ht_U0_equiv T)
    ht_U0_Ba
  let G : StackOver.Hom P_ac (StackOver.twoFibreProduct ψ_Ba hΩ_to_Ba) :=
    StackOver.Hom.mk' F (fun T x =>
      (hom_eq (yoneda.obj (Spec (CommRingCat.of K))) ((Y.toBase.app ⟨op T⟩).toFunctor.map
        ((cF.hom.as.app ⟨op T⟩).toNatTrans.app x))).trans
        ((StackOver.twoFibreProductFst (a.commonFst c q) (a.commonFst b q)).str_app T x))
  have hG : G.left = F := StackOver.Hom.toStrongTrans_mk' _ _
  refine ⟨G, ?_, ⟨eqToIso (congrArg (fun z => z.vcomp
    (StackOver.twoFibreProductFst ψ_Ba hΩ_to_Ba).left) hG) ≪≫ cF⟩⟩
  rw [hG]
  exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr (fun T => hF _)

end EdidinGrahamBundleAssembly

end HodgeAtoms.Stack
