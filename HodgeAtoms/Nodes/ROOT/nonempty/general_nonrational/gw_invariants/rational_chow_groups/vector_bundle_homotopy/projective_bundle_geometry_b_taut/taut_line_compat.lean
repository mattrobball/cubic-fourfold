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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.taut_line_compat_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestSection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestPoint

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The tautological line compatibility in step (b) of projective bundle geometry: for a
closed substack inclusion `incl : WOver -> Y`, with `FW` the pullback of `F` along `incl`,
`PW` the projective bundle package of `FW` over `WOver` with tautological line `tautW`,
`P` the projective bundle of `F` over `Y` with projection `p` and tautological line
`taut`, and a morphism `L : PW.1 -> P` over `incl` (i.e. `L` followed by `p` is the
projective bundle projection of `PW` followed by `incl`), the pullback of the
tautological line along `L` is isomorphic to `tautW.line`, compatibly with the
tautological inclusions through the canonical pullback-comparison isomorphisms. -/
theorem tautLineCompat {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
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
        incl.left)
    (hsecL : ∀ z : (stackProjectiveBundle WOver hW
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hW
          (stackFiniteLocallyFree_pullback incl.left F) ρ
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t))).1.X.toSchPseudofunctor.CoGrothendieck,
      HEq (stackProjTestSection Y hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)
          ((Pseudofunctor.CoGrothendieck.map L).obj z))
        ((nativePullbackSectionsIso Y WOver hY.1 hW incl F hF).hom.app
          (op (stackProjTestPoint WOver hW
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F))
            (stackFiniteLocallyFree_toEtale_hasRank hW
              (stackFiniteLocallyFree_pullback incl.left F) ρ
              (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t)) z))
          (stackProjTestSection WOver hW
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback incl.left F))
            (stackFiniteLocallyFree_toEtale_hasRank hW
              (stackFiniteLocallyFree_pullback incl.left F) ρ
              (fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t)) z))) :
    let FW := stackFiniteLocallyFree_pullback incl.left F
    let hFW : ∀ (x : WOver.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (FW.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t
    let PW := stackProjectiveBundle WOver hW (stackFiniteLocallyFree_toEtale FW)
      (stackFiniteLocallyFree_toEtale_hasRank hW FW ρ hFW)
    let tautW := stackTautologicalLineSubbundle WOver hW FW hFW
    let P := stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)
    let p := stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    ∃ hLine : (stackFiniteLocallyFree_pullback L taut.line).carrier ≅
        tautW.line.carrier,
      hLine.inv ≫
        stackFiniteLocallyFree_pullbackMap L taut.inclusion ≫
        (stackFiniteLocallyFree_pullbackCompIso L p.left F).hom ≫
        eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) hL') ≫
        (stackFiniteLocallyFree_pullbackCompIso PW.2.left incl.left F).inv =
      tautW.inclusion := by
  intro FW hFW PW tautW P p taut
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
  let FW_et := stackFiniteLocallyFree_toEtale FW
  let hFW_et := stackFiniteLocallyFree_toEtale_hasRank hW FW ρ hFW
  let Gsec := stackProjectiveBundleSections hW FW_et hFW_et
  let Fsec := stackProjectiveBundleSections hY.1 F_et hF_et
  let p0 : WOver.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := incl.left
  let α : Gsec ≅ (Pseudofunctor.CoGrothendieck.map p0).op ⋙ Fsec :=
    nativePullbackSectionsIso Y WOver hY.1 hW incl F hF
  let RHS : (stackFiniteLocallyFree_pullback L taut.line).carrier ⟶
      (stackFiniteLocallyFree_pullback PW.2.left FW).carrier :=
    stackFiniteLocallyFree_pullbackMap L taut.inclusion ≫
      (stackFiniteLocallyFree_pullbackCompIso L p.left F).hom ≫
      eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) hL') ≫
      (stackFiniteLocallyFree_pullbackCompIso PW.2.left p0 F).inv
  let φ := stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY.1 F hF
  let ψ := stackProjectiveBundle_testModuleIsoPullbackCompatible WOver hW FW hFW
  have hpt : ∀ z : PW.1.X.toSchPseudofunctor.CoGrothendieck,
      ∃ ηz : (stackFiniteLocallyFree_pullback L taut.line).carrier.val.obj (op z) ≅
          tautW.line.carrier.val.obj (op z),
        ηz.inv ≫ RHS.val.app (op z) = tautW.inclusion.val.app (op z) :=
    tautLineCompat_point Y hY F hF WOver hW incl L hL' hsecL
  have hinjW : ∀ z : PW.1.X.toSchPseudofunctor.CoGrothendieck,
      Function.Injective (tautW.inclusion.val.app (op z)) :=
    fun z => stackTautologicalIncl_app_injective WOver hW FW hFW z
  choose ηz hηz using hpt
  have hRHS_inj : ∀ z : PW.1.X.toSchPseudofunctor.CoGrothendieck,
      Function.Injective (RHS.val.app (op z)) := by
    intro z
    have h : RHS.val.app (op z) = (ηz z).hom ≫ tautW.inclusion.val.app (op z) :=
      (Iso.hom_inv_id_assoc (ηz z) (RHS.val.app (op z))).symm.trans
        (congrArg ((ηz z).hom ≫ ·) (hηz z).symm).symm
    rw [h]
    haveI : IsIso (ηz z).hom := Iso.isIso_hom (ηz z)
    exact (hinjW z).comp (ConcreteCategory.bijective_of_isIso (ηz z).hom).1
  let hLineInv_pres : tautW.line.carrier.val ≅
      (stackFiniteLocallyFree_pullback L taut.line).carrier.val :=
    PresheafOfModules.isoMk (fun z => (ηz z.unop).symm) (by
      intro z₁ z₂ f
      apply ModuleCat.hom_ext
      ext s
      apply hRHS_inj z₂.unop
      have hL1 := congrArg (fun φ => φ.hom s) (tautW.inclusion.val.naturality f)
      have hR1 := congrArg (fun φ => φ.hom (((ηz z₁.unop).inv).hom s)) (RHS.val.naturality f)
      have hz1 := congrArg (fun φ => φ.hom s) (hηz z₁.unop)
      have hz2 := congrArg (fun φ => φ.hom (tautW.line.carrier.val.map f s)) (hηz z₂.unop)
      change RHS.val.app z₂ (((ηz z₂.unop).inv).hom (tautW.line.carrier.val.map f s)) =
        RHS.val.app z₂ ((stackFiniteLocallyFree_pullback L taut.line).carrier.val.map f
          (((ηz z₁.unop).inv).hom s))
      exact hz2.trans (hL1.trans ((congrArg
        ((stackFiniteLocallyFree_pullback PW.2.left FW).carrier.val.map f) hz1.symm).trans
          hR1.symm)))
  let hLine : (stackFiniteLocallyFree_pullback L taut.line).carrier ≅ tautW.line.carrier :=
    { hom := ⟨hLineInv_pres.inv⟩
      inv := ⟨hLineInv_pres.hom⟩
      hom_inv_id := SheafOfModules.hom_ext hLineInv_pres.inv_hom_id
      inv_hom_id := SheafOfModules.hom_ext hLineInv_pres.hom_inv_id }
  refine ⟨hLine, ?_⟩
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro z
  exact hηz z.unop

end HodgeAtoms.Stack
