module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.direct_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.scheme_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.system_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.etale_family_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.charts_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] derivedSheafMonoidalClosedData
attribute [local instance] pullback_symmetric_monoidal

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
set_option quotPrecheck false in
local notation "Unit[" X "]" => Functor.obj (DerivedCategory.singleFunctor (Mod[X]) 0)
  (SheafOfModules.unit (ringCatSheaf (Ring[X])))
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)

/-- Trace duality for a finite locally free coefficient, checked on an
étale refinement of a Deligne–Mumford atlas. -/
theorem nodalSingleTrace_isIso_of_affineCharts
    {X S : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X S)
    (s : StackInGroupoids.Hom S (schemeStack (Spec (CommRingCat.of ℂ))))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hproper : IsProperStack f)
    (hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) f)
    (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (hCharts : hasAffineNodalSchemeCharts f)
    (tr : SchemeNodalTraceFamily.{0}) (htr : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem (@tr))
    (V : Mod[X])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    :
    let D := (system.descent f hX hS hCharts).data
    let A := (Single[X]).obj V
    let H := (Shift[X]).obj D.line
    IsIso (etaleNodalTraceDuality f hX hS A H D.trace) := by
  intro D A H
  have hf : IsRepresentableWith (fun _ _ _ => True) f := by
    refine ⟨hflat.1, hflat.2.1, fun T t => ?_⟩
    obtain ⟨R, -⟩ := hflat.2.2 T t
    exact ⟨R, trivial⟩
  have hP := nodalDirectImage_perfect_of_affineCharts f s hX hS hf hCharts tr htr V hV
  let P := (R(E[f,hS,hX])).obj A
  let δ := etaleNodalTraceDuality f hX hS A H D.trace
  obtain ⟨W, p, hp, hs⟩ := hS.exists_etale_atlas
  refine dmStack_etaleDerived_isIso_of_atlasRefinement hS p hp hs δ fun x => ?_
  obtain ⟨U, r, -, hr, hit, ⟨cell⟩⟩ := (hasAffineNodalSchemeCharts_iff f).mp hCharts W p x
  have het : IsRepresentableWith (HoldsViaSome @Etale) U.toBase := by
    refine isRepresentableWith_of_iso cell ?_
    rw [schemeStackMap_def]
    exact isRepresentableWith_etale_ofPresheafHom_vcomp r p hp
  refine ⟨U.base, r, U.toBase, hr, hit, ⟨cell⟩, ?_⟩
  rw [dmStackDerivedPullback_eq]
  have hsq : IsTwoCartesian U.toCurve (schemeStackMap U.family) f U.toBase :=
    ⟨U.cartesian.square, U.cartesian.apex_eq, U.cartesian.fst_heq, U.cartesian.snd_heq⟩
  have hc := hasAffineNodalSchemeCharts_of_isTwoCartesian hsq
    (system.closed f U.toBase hX hS (DM[U.base]) hCharts).2
  have hδ := nodalChart_single_trace_isIso f s hX hS hproper hflat hfp tr htr system V hV U hc
  have hSq := etaleTraceSquare_of_system U.cartesian hX hS (DM[U.curve]) (DM[U.base])
    hf het hCharts hc system V hV hP
  rw [EtaleTraceDualityBaseChangeSquare_def, EtaleTraceDualityBaseChangeSquareWith_def] at hSq
  obtain ⟨_, hpBc, hbBc, hDirDual, hIntDual, hSqComm⟩ := hSq
  let K := L(E[U.toBase,hS,DM[U.base]])
  let intDual := (K.ihomComparison P).app (Unit[S]) ≫
      (ihom (K.obj P)).map (etaleStructureSheafPullback U.toBase hS (DM[U.base]))
  have hComp : IsIso (K.map δ ≫ intDual) := by
    rw [hSqComm]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right (K.map δ) intDual

end HodgeAtoms
