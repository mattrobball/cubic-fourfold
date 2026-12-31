module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_common_refinement_same_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinCompletedCap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point_height
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.etale_scheme_height_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The height of a point of a representable etale chart over the generic point of an
integral closed substack over a field is the dimension of the substack. Step of
`dm_stack_flat_inverse_image_generic_points`. -/
@[blueprint "etale_chart_generic_height"]
theorem etaleChart_generic_height
    (K : Type u) [Field K] {Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack Y)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (s : U ⟶ Spec (CommRingCat.of K))
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hs : LocallyOfFiniteType s) (u : U)
    (hu : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (StackPoints.ofScheme p u) Set.univ) :
    (Order.height u : WithBot ℕ∞) = W.dimension := by
  classical
  obtain ⟨T, t, htE, htS⟩ := W.etaleAtlas_exists
  have hWprops := closedSubstack_inherits_stack_properties Y W
  obtain ⟨hWdm, _hWsep, hWft⟩ := hWprops
  have hEtaleToSmooth : ∀ {F : SchPseudofunctor.{u}} {U' : Scheme.{u}}
      (q : (schemeStack U').toSchPseudofunctor.StrongTrans F),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Smooth) q := by
    intro F U' q ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun T' t' => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 T' t'
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  have hWft_copy := hWft
  obtain ⟨_, A0, _hqc, hlft0⟩ := hWft_copy
  let AT : SmoothAtlas W.W.toStack.toSchPseudofunctor :=
    { U := T
      map := t
      isSmooth := hEtaleToSmooth t htE
      isSurjective := htS }
  let sT : T ⟶ Spec (CommRingCat.of K) :=
    (W.W.toStackOver Y).str
      ((t.app (.mk (Opposite.op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
  have hlftT : LocallyOfFiniteType sT :=
    finite_type_atlas_lft_transfer _ hWdm.isAlgebraicStack A0 AT hlft0
  haveI : LocallyOfFiniteType sT := hlftT
  have hTnoeth : IsLocallyNoetherian T :=
    LocallyOfFiniteType.isLocallyNoetherian sT
  haveI : LocallyOfFiniteType s := hs
  have hUnoeth : IsLocallyNoetherian U :=
    LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨b, hb0eq0⟩ :=
    smoothAtlas_pointOfScheme_surjective W.W.toStack AT (StackPoints.ofScheme p u)
  have hb0eq : StackPoints.ofScheme t b = StackPoints.ofScheme p u := hb0eq0
  have hbgen : b ∈ genericPoints T := by
    apply (Stacks.Chow.mem_genericPoints_iff_coheight_eq_zero b).mpr
    have hco : @Order.coheight T (specializationPreorder T) b =
        @Order.coheight (StackPoints W.W.toStack)
          (specializationPreorder (StackPoints W.W.toStack))
          (StackPoints.ofScheme t b) :=
      etaleChart_coheight (W.W.toStackOver Y) ⟨hWdm, _hWsep, hWft⟩ t htE b
    rw [hb0eq] at hco
    letI : Preorder (StackPoints W.W.toStack) :=
      specializationPreorder (StackPoints W.W.toStack)
    have hmax : IsMax (StackPoints.ofScheme p u) := by
      intro y _hy
      show StackPoints.ofScheme p u ⤳ y
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      have hdef : closure ({StackPoints.ofScheme p u} :
          Set (StackPoints W.W.toStack)) = Set.univ := hu.def
      exact specializes_iff_mem_closure.mpr (hdef.symm ▸ Set.mem_univ y)
    have hco0 : @Order.coheight _ (specializationPreorder (StackPoints W.W.toStack))
        (StackPoints.ofScheme p u) = 0 := hmax.coheight_eq_zero
    exact hco.trans hco0
  obtain ⟨d, hd⟩ := integralClosedSubstack_dimension_eq_natCast W
  have hheightb : Order.height b = (d : ℕ∞) :=
    atlas_generic_point_height K W d hd T t htE htS b hbgen
  have hPeq : StackPoints.ofScheme p u = StackPoints.ofScheme t b := hb0eq.symm
  have hP : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U p u =
      dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t b := by
    rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
    exact hPeq
  obtain ⟨C, _hCnoeth, fU, fT, c, hfUet, hfTet, hfcU, hfcT⟩ :=
    inverseImageAtlasCommonRefinementOfSamePoint U hUnoeth p hp u T hTnoeth t htE b hP
  haveI : Etale fU := hfUet
  haveI : Etale fT := hfTet
  haveI : LocallyOfFiniteType (fT ≫ sT) := inferInstance
  haveI : LocallyOfFiniteType (fU ≫ s) := inferInstance
  have hTheight : @Order.height _ (specializationPreorder T) b =
      @Order.height _ (specializationPreorder C) c := by
    have h := etaleScheme_height_eq (fT ≫ sT) sT fT rfl c
    have hbc : fT.base c = b := hfcT
    rwa [hbc] at h
  have hUheight : @Order.height _ (specializationPreorder U) u =
      @Order.height _ (specializationPreorder C) c := by
    have h := etaleScheme_height_eq (fU ≫ s) s fU rfl c
    have huc' : fU.base c = u := hfcU
    rwa [huc'] at h
  have hheightu : Order.height u = (d : ℕ∞) := by
    rw [hUheight, ← hTheight]
    exact hheightb
  rw [hd]
  exact_mod_cast hheightu

end HodgeAtoms.Stack
