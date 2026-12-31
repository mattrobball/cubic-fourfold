module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.normalizedLine.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_pushforward_nodal_dualizing_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartImageExistence.representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartImageExistence.apex_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartImageExistence.prestable_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.compose_square
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)


local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

/-- Suppose an invertible quasi-coherent module has ordinary and shifted line identifications on all charts, related by the invertible native single comparison and shifted pullback. On each chart these identifications extend to a normalized direct image comparison, with both the native and the Cartesian comparison maps invertible. -/
theorem nodalChartImageExistence (tr : SchemeNodalTraceFamily.{u})
    (htr : IsNormalizedSchemeTraceFamily tr) {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    (line : Mod[X]) (hi : TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf (Oet[X])) line)
    (hq : SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[X])) line)
    (b : ∀ U : NodalSchemeChart f,
        (P(E[U.toCurve,hX,DM[U.curve]])).obj line ≅ U.etaleLine)
      (s : ∀ U : NodalSchemeChart f, letI := U.prestable
        (L(E[U.toCurve,hX,DM[U.curve]])).obj ((Shift[X]).obj line) ≅
          (J[U.curve]).obj As[U.curve,U.family])
    (hn : ∀ U : NodalSchemeChart f, letI := U.prestable
        IsIso (nativeEtaleSingleComparison U.curve (-1) ωs[U.family]) ∧
        (s U).hom ≫ nativeEtaleSingleComparison U.curve (-1) ωs[U.family] =
          shiftedLinePullback E[U.toCurve,hX,DM[U.curve]] line U.etaleLine (b U).hom)
    (U : NodalSchemeChart f) :
    ∃ c : NodalTraceChartComparison (hX := hX) (hS := hS) line U,
      c.line = b U ∧ c.shifted = s U ∧ c.normalizedImage := by
  have _ := htr
  have _ := hi
  have _ := hq
  have _ := hn
  have : PrestableFamily U.family := U.prestable
  have hpush : IsIso ((nativeEtaleDerivedPushforwardComparison U.family).app
      As[U.curve, U.family]) :=
    nativeEtaleDerivedPushforwardComparison_isIso_of_nodalDualizingLine U
  have hf_rep : IsRepresentableWith (fun _ _ _ => True) f :=
    nodalChart_isRepresentable f hf
  have hmate : IsIso (nodalCartesianDerivedComparison U.cartesian hX hS DM[U.curve] DM[U.base]
      ((Shift[X]).obj line)) := by
    refine isIso_of_etaleSchemeCover U.base _ fun x => ?_
    obtain ⟨D, V, v, u, -, hDet, hVaff, hv, hit, ⟨e⟩⟩ :=
      exists_etale_factor_nodalChart_univ f hS hf U.toBase x
    refine ⟨V, v, hv, hit, ?_⟩
    have : CompactSpace D.base := D.baseCompact
    have : QuasiSeparatedSpace D.base := D.baseQuasiSeparated
    have : CompactSpace U.base := U.baseCompact
    have : QuasiSeparatedSpace U.base := U.baseQuasiSeparated
    have : IsAffine V := hVaff
    have : PrestableFamily D.family := D.prestable
    have hP := dmStackFibreProduct_isDeligneMumford f ((schemeStackMap v).vcomp U.toBase)
      hX hS DM[V]
    have hd : IsIso (nodalCartesianDerivedComparison D.cartesian hX hS DM[D.curve] DM[D.base]
        ((Shift[X]).obj line)) :=
      nodalCartesianDerivedComparison_isIso_of_etale_univ D.cartesian hX hS DM[D.curve]
        DM[D.base] hf_rep hDet ((Shift[X]).obj line)
    obtain ⟨t, ht⟩ := nodalCartesianDerivedComparison_isIso_of_prestable_scheme D.family u
      ((L(E[D.toCurve, hX, DM[D.curve]])).obj ((Shift[X]).obj line)) (s D)
    obtain ⟨o, ho⟩ := exists_isIso_comparison_of_composite_univ D.cartesian t e.symm
      hX hS DM[D.curve] DM[D.base] DM[pullback D.family u] DM[V] ((Shift[X]).obj line) hd ht
    have hcanon := (nodalCartesianDerivedComparison_isIso_iff_twoFibreProduct o hX hS
      DM[pullback D.family u] DM[V] hP ((Shift[X]).obj line)).mp ho
    obtain ⟨t', ht'⟩ := nodalCartesianDerivedComparison_isIso_of_prestable_scheme U.family v
      ((L(E[U.toCurve, hX, DM[U.curve]])).obj ((Shift[X]).obj line)) (s U)
    obtain ⟨o', he⟩ := exists_cartesianSquareCell_hcomp U.cartesian t'
    have ho' := (nodalCartesianDerivedComparison_isIso_iff_twoFibreProduct o' hX hS
      DM[pullback U.family v] DM[V] hP ((Shift[X]).obj line)).mpr hcanon
    have hres := isIso_map_of_pastedComparison_univ U.cartesian t' o' he hX hS
      DM[U.curve] DM[U.base] DM[pullback U.family v] DM[V] ((Shift[X]).obj line) ho'
      (by rw [dmStackDerivedPullback_eq]; exact ht')
    simpa only [dmStackDerivedPullback_eq] using hres
  have : IsIso ((nativeEtaleDerivedPushforwardComparison U.family).app
      As[U.curve, U.family]) := hpush
  have : IsIso (nodalCartesianDerivedComparison U.cartesian hX hS DM[U.curve] DM[U.base]
      ((Shift[X]).obj line)) := hmate
  let qE := E[schemeStackMap U.family, DM[U.base], DM[U.curve]]
  let pushComp := (nativeEtaleDerivedPushforwardComparison U.family).app As[U.curve, U.family]
  let m := nodalCartesianDerivedComparison U.cartesian hX hS DM[U.curve] DM[U.base]
    ((Shift[X]).obj line)
  let c : NodalTraceChartComparison (hX := hX) (hS := hS) line U :=
    { line := b U
      shifted := s U
      image := asIso m ≪≫ (unboundedTotalDirectImage qE).mapIso (s U) ≪≫ (asIso pushComp).symm }
  refine ⟨c, rfl, rfl, ?_⟩
  refine NodalTraceChartComparison.normalizedImage_of_parts c hpush hmate ?_
  change (m ≫ (unboundedTotalDirectImage qE).map (s U).hom ≫ inv pushComp) ≫ pushComp =
    m ≫ (unboundedTotalDirectImage qE).map (s U).hom
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms
