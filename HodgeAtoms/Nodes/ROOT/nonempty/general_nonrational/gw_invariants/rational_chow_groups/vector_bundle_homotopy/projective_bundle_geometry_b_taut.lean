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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.native_pullback_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.scheme_tautological_line_base_change_crossing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.full_substack_lift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.taut_incl_app_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.taut_point_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.taut_line_compat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestSection
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.taut_transport

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of part (b) of projective bundle geometry: the inverse image of an integral closed
substack W under a projective bundle projection is the projective bundle of the restricted
bundle over W, compatibly with the tautological lines. -/
@[blueprint "projective_bundle_geometry_b_taut"]
theorem projectiveBundleGeometryB_taut
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) :
    let B := Spec (CommRingCat.of K)
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    ∀ (W : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack P),
      Z.W.objects.prop = (inverseImage p.left W.W.objects).prop →
      IsInverseImageComponent p W Z →
      ∃ (hWdm : IsDeligneMumford W.W.toStack),
        let WOver : StackOver B := W.W.toStackOver Y
        let FW := stackFiniteLocallyFree_pullback (W.W.inclusionOver Y).left F
        let hFW : ∀ (x : WOver.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (FW.pullback x).rank t = ρ :=
          fun x t => hF ((Pseudofunctor.CoGrothendieck.map (W.W.inclusionOver Y).left).obj x) t
        let PW := stackProjectiveBundle WOver hWdm (stackFiniteLocallyFree_toEtale FW)
          (stackFiniteLocallyFree_toEtale_hasRank hWdm FW ρ hFW)
        let tautW := stackTautologicalLineSubbundle WOver hWdm FW hFW
        let ZOver : StackOver B := Z.W.toStackOver P
        ∃ (e : StackOver.Hom PW.1 ZOver)
          (hWsq : (e.left ≫ (Z.W.inclusionOver P).left) ≫ p.left =
            PW.2.left ≫ (W.W.inclusionOver Y).left),
          StackInGroupoids.Hom.IsFiberwiseEquiv e.left ∧
          ∃ hLine : (stackFiniteLocallyFree_pullback
              (e.left ≫ (Z.W.inclusionOver P).left) taut.line).carrier ≅
              tautW.line.carrier,
            hLine.inv ≫
              stackFiniteLocallyFree_pullbackMap
                (e.left ≫ (Z.W.inclusionOver P).left) taut.inclusion ≫
              (stackFiniteLocallyFree_pullbackCompIso
                (e.left ≫ (Z.W.inclusionOver P).left) p.left F).hom ≫
              eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) hWsq) ≫
              (stackFiniteLocallyFree_pullbackCompIso
                PW.2.left (W.W.inclusionOver Y).left F).inv =
            tautW.inclusion := by
  intro B F_et hF_et P p taut W Z hprop _hcomp
  have hW' := closedSubstack_inherits_stack_properties Y W
  refine ⟨hW'.1, ?_⟩
  intro WOver FW hFW PW tautW ZOver
  let FW_et := stackFiniteLocallyFree_toEtale FW
  let hFW_et := stackFiniteLocallyFree_toEtale_hasRank hW'.1 FW ρ hFW
  let Gsec := stackProjectiveBundleSections hW'.1 FW_et hFW_et
  let Fsec := stackProjectiveBundleSections hY.1 F_et hF_et
  let p0 : WOver.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
    (W.W.inclusionOver Y).left
  let α : Gsec ≅ (Pseudofunctor.CoGrothendieck.map p0).op ⋙ Fsec :=
    nativePullbackSectionsIso Y WOver hY.1 hW'.1 (W.W.inclusionOver Y) F hF
  have hgroupY : IsGroupoidValued Y.X.toSchPseudofunctor :=
    fun T => Y.X.isGroupoid_obj ⟨op T⟩
  have hgroupW : IsGroupoidValued WOver.X.toSchPseudofunctor :=
    fun T => WOver.X.isGroupoid_obj ⟨op T⟩
  obtain ⟨L', hL', sqAt, hL'eq, _⟩ :=
    totalStackPresheafBaseChangeSquareAt_eqMap_comm_eqToIso p0 hgroupW hgroupY Gsec Fsec α
  subst hL'eq
  let L : PW.1.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor :=
    totalStackPresheafBaseChangeMap p0 Gsec Fsec α.hom
  have hstrL : ∀ (T : Scheme.{u}) (x : PW.1.X.toSchPseudofunctor.obj (.mk (op T))),
      P.str ((L.app (.mk (op T))).toFunctor.obj x) = PW.1.str x := by
    intro T x
    have hobj : ((p.left.app (.mk (op T))).toFunctor.obj
        ((L.app (.mk (op T))).toFunctor.obj x)) =
        ((p0.app (.mk (op T))).toFunctor.obj
          ((PW.2.left.app (.mk (op T))).toFunctor.obj x)) :=
      Functor.congr_obj (congrArg (fun η => (η.app (.mk (op T))).toFunctor) hL') x
    have e1 : P.str ((L.app (.mk (op T))).toFunctor.obj x) =
        Y.str ((p.left.app (.mk (op T))).toFunctor.obj
          ((L.app (.mk (op T))).toFunctor.obj x)) := rfl
    have e2 : PW.1.str x = WOver.str
        ((PW.2.left.app (.mk (op T))).toFunctor.obj x) := rfl
    rw [e1, e2, hobj]
    exact (W.W.inclusionOver Y).str_app T _
  let uP : StackOver.Hom PW.1 P := StackOver.Hom.mk' L hstrL
  have hsq : uP.left ≫ p.left = PW.2.left ≫ (W.W.inclusionOver Y).left := hL'
  have hZprop : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : PW.1.X.toSchPseudofunctor.obj T),
      Z.W.objects.prop T ((uP.left.app T).toFunctor.obj w) := by
    intro T w
    rw [hprop]
    show W.W.objects.prop T ((p.left.app T).toFunctor.obj ((uP.left.app T).toFunctor.obj w))
    have hobj : ((p.left.app T).toFunctor.obj ((uP.left.app T).toFunctor.obj w)) =
        (((W.W.inclusionOver Y).left.app T).toFunctor.obj
          ((PW.2.left.app T).toFunctor.obj w)) :=
      Functor.congr_obj (congrArg (fun η => (η.app T).toFunctor) hsq) w
    rw [hobj]
    exact ((PW.2.left.app T).toFunctor.obj w).property
  letI : Z.W.objects.IsClosedUnderMapObj := Z.W.isClosedUnderMapObj
  let eL : StackInGroupoids.Hom PW.1.X ZOver.X :=
    fullSubstackLift Z.W.objects Z.W.isStack uP.left hZprop
  have hvcompL : eL ≫ (Z.W.inclusionOver P).left = uP.left :=
    ClosedSubstack.lift_comp_inclusion Z.W uP.left hZprop
  let e : StackOver.Hom PW.1 ZOver := StackOver.Hom.mk' eL (by
    intro T x
    have h1 := (Z.W.inclusionOver P).str_app T ((eL.app (.mk (op T))).toFunctor.obj x)
    rw [← h1]
    have hobj : (((Z.W.inclusionOver P).left.app (.mk (op T))).toFunctor.obj
        ((eL.app (.mk (op T))).toFunctor.obj x)) =
        ((L.app (.mk (op T))).toFunctor.obj x) :=
      Functor.congr_obj (congrArg (fun η => (η.app (.mk (op T))).toFunctor) hvcompL) x
    rw [hobj]
    exact hstrL T x)
  have hvcomp : e.left ≫ (Z.W.inclusionOver P).left = L := hvcompL
  have hWsq : (e.left ≫ (Z.W.inclusionOver P).left) ≫ p.left =
      PW.2.left ≫ (W.W.inclusionOver Y).left :=
    (congrArg (· ≫ p.left) hvcomp).trans hL'
  have hfib : StackInGroupoids.Hom.IsFiberwiseEquiv e.left :=
    fullSubstackLift_isFiberwiseEquiv_of_twoCartesian p.left W.W Z.W hprop L PW.2.left hZprop sqAt
  have hsecAll : ∀ z : PW.1.X.toSchPseudofunctor.CoGrothendieck,
      HEq (stackProjTestSection Y hY.1 F_et hF_et ((Pseudofunctor.CoGrothendieck.map L).obj z))
        (α.hom.app (op (stackProjTestPoint WOver hW'.1 FW_et hFW_et z))
          (stackProjTestSection WOver hW'.1 FW_et hFW_et z)) :=
    fun z => totalStackPresheafBaseChangeMap_obj_section p0 Gsec Fsec α.hom z
  have hlineL : ∃ hLine : (stackFiniteLocallyFree_pullback L taut.line).carrier ≅
        tautW.line.carrier,
      hLine.inv ≫
        stackFiniteLocallyFree_pullbackMap L taut.inclusion ≫
        (stackFiniteLocallyFree_pullbackCompIso L p.left F).hom ≫
        eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) hL') ≫
        (stackFiniteLocallyFree_pullbackCompIso PW.2.left p0 F).inv =
      tautW.inclusion :=
    tautLineCompat Y hY F hF WOver hW'.1 (W.W.inclusionOver Y) L hL' hsecAll
  exact ⟨e, hWsq, hfib, taut_transport hvcomp F taut.inclusion tautW.inclusion hL' hlineL⟩

end HodgeAtoms.Stack
