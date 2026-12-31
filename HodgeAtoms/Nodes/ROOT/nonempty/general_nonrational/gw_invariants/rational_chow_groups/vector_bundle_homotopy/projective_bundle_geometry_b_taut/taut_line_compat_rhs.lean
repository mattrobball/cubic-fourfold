module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_twist_cancel
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_test_pullback_point
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.scheme_tautological_incl_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.scheme_tautological_section_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.native_pullback_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.scheme_tautological_line_base_change_crossing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.full_substack_lift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.taut_incl_app_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.taut_point_compat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestSection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestPoint

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Removing identity morphisms from a fourfold composite in any category. -/
theorem tautLineCompat_id {C : Type*} [CategoryTheory.Category C] {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) : f ≫ 𝟙 B ≫ g ≫ 𝟙 D = f ≫ g := by
  simp

/-- The pullback of the tautological inclusion along `L`, unlike its component form, at
every test point of `PW.1` is the tautological inclusion component at the image point. -/
theorem tautLineCompat_pm {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (WOver : StackOver (Spec (CommRingCat.of K))) (hW : IsDeligneMumford WOver.X)
    (incl : StackOver.Hom WOver Y)
    (L : (stackProjectiveBundle WOver hW
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hW
          (stackFiniteLocallyFree_pullback incl.left F) ρ
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t))).1.X.toSchPseudofunctor ⟶
      (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)).X.toSchPseudofunctor) :
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    ∀ z : (stackProjectiveBundle WOver hW (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F)) (stackFiniteLocallyFree_toEtale_hasRank hW (stackFiniteLocallyFree_pullback incl.left F) ρ (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t))).1.X.toSchPseudofunctor.CoGrothendieck,
      (stackFiniteLocallyFree_pullbackMap L taut.inclusion).val.app (op z) =
        stackTautologicalInclusionApp Y hY.1 F hF (op ((Pseudofunctor.CoGrothendieck.map L).obj z)) := by
  intro taut
  intro z
  have hPM1 : (stackFiniteLocallyFree_pullbackMap L taut.inclusion).val.app (op z) =
      taut.inclusion.val.app (op ((Pseudofunctor.CoGrothendieck.map L).obj z)) := by
    rw [congrArg (fun f => f.app (op z)) (stackFiniteLocallyFree_pullbackMap_val L taut.inclusion)]
    ext m
    exact TauCeti.PresheafOfModules.pushforward₀_map_app_apply (Pseudofunctor.CoGrothendieck.map L) taut.inclusion.val (op z) m
  exact hPM1.trans rfl

/-- The component computation for the tautological line compatibility in step (b) of
projective bundle geometry: at every test point `z` of the projective bundle `PW.1`, the
component of the composite defining the right-hand side of `tautLineCompat` (pullback of
the tautological inclusion along `L`, followed by the canonical pullback-comparison
isomorphisms) is the tautological inclusion component at the image point, followed by
the canonical identification of the pulled-back bundle. -/

theorem tautLineCompat_rhs {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (WOver : StackOver (Spec (CommRingCat.of K))) (hW : IsDeligneMumford WOver.X)
    (incl : StackOver.Hom WOver Y)
    (L : (stackProjectiveBundle WOver hW
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hW
          (stackFiniteLocallyFree_pullback incl.left F) ρ
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t))).1.X.toSchPseudofunctor ⟶
      (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)).X.toSchPseudofunctor)
    (hL' : L ≫ (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)).left =
      (stackProjectiveBundle WOver hW
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hW
          (stackFiniteLocallyFree_pullback incl.left F) ρ
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t))).2.left ≫
        incl.left) :
    let FW := stackFiniteLocallyFree_pullback incl.left F
    let hFW : ∀ (x : WOver.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (FW.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t
    let PW := stackProjectiveBundle WOver hW (stackFiniteLocallyFree_toEtale FW)
      (stackFiniteLocallyFree_toEtale_hasRank hW FW ρ hFW)
    let P := stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)
    let p := stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    ∀ z : PW.1.X.toSchPseudofunctor.CoGrothendieck,
      (stackFiniteLocallyFree_pullbackMap L taut.inclusion ≫
        (stackFiniteLocallyFree_pullbackCompIso L p.left F).hom ≫
        eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) hL') ≫
        (stackFiniteLocallyFree_pullbackCompIso PW.2.left incl.left F).inv).val.app (op z) =
      stackTautologicalInclusionApp Y hY.1 F hF
          (op ((Pseudofunctor.CoGrothendieck.map L).obj z)) ≫
        eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier.val.obj (op z)) hL') := by
  intro FW hFW PW P p taut
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
  let FW_et := stackFiniteLocallyFree_toEtale FW
  let hFW_et := stackFiniteLocallyFree_toEtale_hasRank hW FW ρ hFW
  intro z
  let zY : P.X.toSchPseudofunctor.CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map L).obj z
  let y : WOver.X.toSchPseudofunctor.CoGrothendieck :=
    stackProjTestPoint WOver hW FW_et hFW_et z
  let x : Y.X.toSchPseudofunctor.CoGrothendieck :=
    stackProjTestPoint Y hY.1 F_et hF_et zY
  have hx_eq : x = (Pseudofunctor.CoGrothendieck.map incl.left).obj y := by
    have h1 := Functor.congr_obj (Pseudofunctor.CoGrothendieck.map_comp_eq L p.left).symm z
    have h2 := Functor.congr_obj (congrArg Pseudofunctor.CoGrothendieck.map hL') z
    have h3 := Functor.congr_obj (Pseudofunctor.CoGrothendieck.map_comp_eq PW.2.left incl.left) z
    exact h1.trans (h2.trans h3)
  have hobjEq : (stackFiniteLocallyFree_pullback p.left F).carrier.val.obj (op zY) =
      (stackFiniteLocallyFree_pullback PW.2.left FW).carrier.val.obj (op z) :=
    congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier.val.obj (op z)) hL'
  have heqToHom : ∀ {q₁ q₂ : PW.1.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor} (hq : q₁ = q₂),
      (eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) hq)).val.app
        (op z) =
      eqToHom (congrArg
        (fun m => (stackFiniteLocallyFree_pullback m F).carrier.val.obj (op z)) hq) := by
    intro q₁ q₂ hq
    cases hq
    simp
  have h1 := stackFiniteLocallyFree_pullbackCompIso_hom_app L p.left F (op z)
  have h2 : (stackFiniteLocallyFree_pullbackCompIso PW.2.left incl.left F).inv.val.app (op z) =
      𝟙 _ := by
    have hh := stackFiniteLocallyFree_pullbackCompIso_hom_app PW.2.left incl.left F (op z)
    have hih := congrArg (fun t => t.val.app (op z))
      (stackFiniteLocallyFree_pullbackCompIso PW.2.left incl.left F).inv_hom_id
    change (stackFiniteLocallyFree_pullbackCompIso PW.2.left incl.left F).inv.val.app (op z) ≫
      (stackFiniteLocallyFree_pullbackCompIso PW.2.left incl.left F).hom.val.app (op z) = 𝟙 _
      at hih
    rw [hh] at hih
    exact (Category.comp_id _).trans hih
  change (stackFiniteLocallyFree_pullbackMap L taut.inclusion).val.app (op z) ≫
      (stackFiniteLocallyFree_pullbackCompIso L p.left F).hom.val.app (op z) ≫
      (eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) hL')).val.app
        (op z) ≫
      (stackFiniteLocallyFree_pullbackCompIso PW.2.left incl.left F).inv.val.app (op z) = _
  have hEapp : (eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier)
        hL')).val.app (op z) =
      eqToHom hobjEq :=
    heqToHom hL'
  have hPM := tautLineCompat_pm Y hY F hF WOver hW incl L z
  rw [h1, h2]
  exact (tautLineCompat_id _ _).trans
    ((congrArg (fun g => (stackFiniteLocallyFree_pullbackMap L taut.inclusion).val.app (op z) ≫ g) hEapp).trans
    (congrArg (fun g => g ≫ eqToHom hobjEq) hPM))

end HodgeAtoms.Stack
