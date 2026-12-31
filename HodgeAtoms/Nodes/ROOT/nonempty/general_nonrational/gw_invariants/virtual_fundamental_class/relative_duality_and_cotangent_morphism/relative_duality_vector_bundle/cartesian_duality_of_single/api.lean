module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api.shiftedBCIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.charts_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_of_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.dual_single_shift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.scheme_perfect_pushforward_single

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option synthInstance.maxSize 512

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] derivedSheafMonoidalClosedData
attribute [local instance] pullback_symmetric_monoidal

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

universe u

/-- On a chosen Cartesian model, the derived comparison for the shifted
line transports the descended trace to the pullback trace. -/
theorem NodalTraceDescentSystem.traceComparison_comp_trace
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T} {tr : SchemeNodalTraceFamily.{u}}
    (system : NodalTraceDescentSystem tr)
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hq : hasAffineNodalSchemeCharts q) :
    let D := (system.descent f hX hS hf).data
    let D' := (system.descent q hY hT hq).data
    let l := shiftedLinePullback E[k,hX,hY] D.line D'.line
      (system.lineBaseChange sq hX hS hY hT hf hq).hom
    nodalCartesianDerivedComparison sq hX hS hY hT ((Shift[X]).obj D.line) ≫
      (R(E[q,hT,hY])).map l ≫ D'.trace =
        (L(E[g,hS,hT])).map D.trace ≫ etaleStructureSheafPullback g hS hT := by
  have ht := (system.traceBaseChange sq hX hS hY hT hf hq).2
  unfold nodalCartesianTraceBaseChange at ht
  rw [Category.assoc] at ht
  exact ht

variable {X S Y T : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
  {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
  {q : StackInGroupoids.Hom Y T} {tr : SchemeNodalTraceFamily.{0}}

/-- Transport the descent system's affine charts to any chosen Cartesian model. -/
theorem NodalTraceDescentSystem.chartsOfSquare (system : NodalTraceDescentSystem tr)
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) : hasAffineNodalSchemeCharts q := by
  let θ := (TwoCartesianSquareAt.mk sq.square sq.apex_eq sq.fst_heq sq.snd_heq).comm
  let e : StackInGroupoids.Hom Y (twoFibreProductStack f g) :=
    twoFibreProductLift.{0, 1, 0, 1} f g k q θ
  have he : e.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro B
    exact twoCartesianSquareAt_lift_app_isEquivalence sq.square k q sq.apex_eq
      sq.fst_heq sq.snd_heq (.mk (Opposite.op B))
  exact hasAffineNodalSchemeCharts_of_equiv e he
    (twoFibreProductLift_sndIso.{0, 1, 0, 1} f g k q θ) (system.closed f g hX hS hT hf).2

/-- For any Cartesian model, base change for the two single degrees and
the degree-zero comparison on one atlas suffice for the descended duality square. -/
theorem NodalTraceDescentSystem.dualitySquareOfSingle (system : NodalTraceDescentSystem tr)
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f)
    (atlas : NodalSchemeChart f)
    (het : IsRepresentableWith (HoldsViaSome @Etale) atlas.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) atlas.toBase)
    (V : Mod[X]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    (hatlas : IsIso (nodalCartesianDerivedComparison atlas.cartesian hX hS
      (DM[atlas.curve]) (DM[atlas.base]) ((Single[X]).obj V)))
    (hzero : IsIso (nodalCartesianDerivedComparison sq hX hS hY hT ((Single[X]).obj V)))
    (hshift : ∀ N : Mod[X], SheafOfModules.isFiniteLocallyFree (Oet[X]) N →
      IsIso (nodalCartesianDerivedComparison sq hX hS hY hT ((Shift[X]).obj N))) :
    let D := (system.descent f hX hS hf).data
    ∃ hq : hasAffineNodalSchemeCharts q,
      let D' := (system.descent q hY hT hq).data
      let lineComparison := shiftedLinePullback E[k,hX,hY] D.line D'.line
        (system.lineBaseChange sq hX hS hY hT hf hq).hom
      EtaleTraceDualityBaseChangeSquare sq hX hS hY hT ((Single[X]).obj V)
        ((Shift[X]).obj D.line) ((Shift[Y]).obj D'.line) lineComparison D.trace D'.trace := by
  have := atlas.prestable
  let D := (system.descent f hX hS hf).data
  have hq := system.chartsOfSquare sq hX hS hT hf
  refine ⟨hq, ?_⟩
  refine etaleTraceDualityBaseChangeSquare_of_chart sq hX hS hY hT V hV atlas het hsurj
    (schemeDerivedIsPerfect_derivedPushforward_single atlas.family) hatlas
    _ _ _ _ _ ?_ hzero ?_ ?_
  · exact shiftedBCIso k hX hY D.line _ D.invertible
      (system.lineBaseChange sq hX hS hY hT hf hq)
  · obtain ⟨hN, ⟨e⟩⟩ := dualSingleShiftIso (X := X) V D.line hV D.invertible
    have := hshift _ hN
    have hn := nodalCartesianDerivedComparison_naturality sq hX hS hY hT e.hom
    apply (isIso_comp_right_iff _
      ((R(E[q,hT,hY])).map ((L(E[k,hX,hY])).map e.hom))).mp
    rw [← hn]
    infer_instance
  · have ht := system.traceComparison_comp_trace sq hX hS hY hT hf hq
    dsimp only at ht
    rw [nodalCartesianDerivedComparison_eq_mate] at ht
    exact ht

end HodgeAtoms
